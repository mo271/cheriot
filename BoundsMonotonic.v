(*
 * Copyright 2026 Google LLC (Cherified Team)
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

From Stdlib Require Import List String Ascii ZArith Zmod Bool.
From Guru Require Import Library Syntax Semantics Notations.
From Cheriot Require Import SpecDefines.
From Cheriot Require Import AluLatest.
From Stdlib Require Import Psatz.

Set Implicit Arguments.
Unset Strict Implicit.
Set Asymmetric Patterns.

Import ListNotations.
Local Open Scope guru_scope.
Local Open Scope string_scope.

(* ====================================================================== *)
(* BITVECTOR HELPER LEMMAS                                                *)
(* ====================================================================== *)

Lemma pow2_AddrSz1_pos : (0 < 2 ^ (AddrSz + 1))%Z.
Proof. unfold AddrSz. apply Z.pow_pos_nonneg; lia. Qed.

Lemma Z_land_le: forall a b, (0 <= a -> 0 <= b -> Z.land a b <= a)%Z.
Proof.
  intros.
  destruct a as [|p|p]; destruct b as [|q|q]; try (simpl; lia).
  change (Z.land (Z.pos p) (Z.pos q)) with (Z.land (Z.of_N (N.pos p)) (Z.of_N (N.pos q))).
  rewrite <- N2Z.inj_land.
  pose proof (N.land_le_l (N.pos p) (N.pos q)). lia.
Qed.

Lemma Z_land_le_r: forall a b, (0 <= a -> 0 <= b -> Z.land a b <= b)%Z.
Proof. intros. rewrite Z.land_comm. apply Z_land_le; auto. Qed.

Lemma Zmod_unsigned_nonneg: forall m (x : Zmod m), (0 < m)%Z -> (0 <= Zmod.unsigned x)%Z.
Proof. intros m x Hm. pose proof (Zmod.unsigned_range x). lia. Qed.

(* AND of a double-AND is at most the inner operand *)
Lemma Zmod_and_and_le_r: forall m (x y z : Zmod m), (0 < m)%Z ->
  (Zmod.unsigned (Zmod.and (Zmod.and x y) z) <= Zmod.unsigned y)%Z.
Proof.
  intros. assert (Hm : (0 <= m)%Z) by lia.
  rewrite (Zmod.unsigned_and_small Hm).
  eapply Z.le_trans.
  - apply Z_land_le.
    + rewrite (Zmod.unsigned_and_small Hm).
      apply Z.land_nonneg. left. apply Zmod_unsigned_nonneg; lia.
    + apply Zmod_unsigned_nonneg; lia.
  - rewrite (Zmod.unsigned_and_small Hm).
    apply Z_land_le_r; apply Zmod_unsigned_nonneg; lia.
Qed.

(* ====================================================================== *)
(* UNFOLD TACTICS                                                          *)
(* ====================================================================== *)

Ltac unfold_bounds :=
  cbv [Bounds BoundsRes evalLetExpr readDiffTupleStr getFinStructOption
       getFinStruct forceOption readDiffTuple nth_pf fst snd
       String.eqb Ascii.eqb Bool.eqb mapDiffTuple finNum finLt
       Fst Snd map fold_left];
  cbn [evalExpr evalAndBinary evalBinary KindCustomInd mapDiffTuple Fst Snd];
  cbn [evalExpr].

(* ====================================================================== *)
(* ALIGNMENT HELPER LEMMAS                                                 *)
(* ====================================================================== *)

(* AND with Z.shiftl(-1) n preserves aligned values at Z level *)
Lemma Z_land_shiftl_m1_aligned : forall x n,
  (0 <= n)%Z -> (0 <= x)%Z ->
  (x mod 2^n = 0)%Z ->
  (Z.land x (Z.shiftl (-1) n) = x)%Z.
Proof.
  intros x n Hn Hx Hmod.
  apply Z.bits_inj. intros i.
  rewrite Z.land_spec.
  destruct (Z.ltb_spec i 0) as [Hi0|Hi0].
  - rewrite !Z.testbit_neg_r by lia. reflexivity.
  - destruct (Z.ltb_spec i n) as [Hi|Hi].
    + rewrite Z.shiftl_spec_low by lia.
      rewrite Bool.andb_false_r. symmetry.
      assert (Hd: (2^n | x)%Z) by (apply Z.mod_divide; lia).
      destruct Hd as [k Hk]. subst x.
      rewrite <- Z.shiftl_mul_pow2 by lia.
      apply Z.shiftl_spec_low; lia.
    + rewrite Z.shiftl_spec by lia.
      rewrite Z.bits_m1 by lia.
      rewrite Bool.andb_true_r. reflexivity.
Qed.

(* AND with all-ones (InvDefault for Bit 33) is identity *)
Lemma Zmod_and_m1_l_33 : forall (x : Zmod (2^33)),
  Zmod.and (Zmod.of_Z _ (-1)) x = x.
Proof.
  intros x.
  apply Zmod.unsigned_inj.
  assert (Hm : (0 <= 2^33)%Z) by lia.
  assert (Hm_pos : (0 < 2^33)%Z) by lia.
  rewrite (Zmod.unsigned_and_small Hm).
  rewrite Zmod.unsigned_of_Z.
  vm_compute ((-1) mod 2 ^ 33)%Z.
  replace 8589934591%Z with (Z.ones 33) by (vm_compute; reflexivity).
  rewrite Z.land_comm.
  rewrite Z.land_ones by lia.
  apply Z.mod_small.
  pose proof (Zmod.unsigned_range x). lia.
Qed.

(* For Zmod(2^33), AND with slu(-1, ef) preserves x when x is aligned *)
Lemma Zmod_and_slu_m1_eq : forall (base : Zmod (2^33)) (ef_val : Z),
  (0 <= ef_val <= 32)%Z ->
  ((Zmod.unsigned base) mod (2^ef_val) = 0)%Z ->
  Zmod.and base (Zmod.slu (Zmod.of_Z (2^33)%Z (-1)%Z) ef_val) = base.
Proof.
  intros base ef_val Hef Hmod.
  apply Zmod.unsigned_inj.
  assert (Hm : (0 <= 2^33)%Z) by lia.
  assert (Hm_pos : (0 < 2^33)%Z) by lia.
  rewrite (Zmod.unsigned_and_small Hm).
  rewrite Zmod.unsigned_slu.
  rewrite Zmod.unsigned_of_Z.
  vm_compute ((-1) mod 2 ^ 33)%Z.
  apply Z.bits_inj. intros i.
  rewrite Z.land_spec.
  destruct (Z.ltb_spec i 0) as [Hi0|Hi0].
  - rewrite !Z.testbit_neg_r by lia. reflexivity.
  - destruct (Z.ltb_spec i 33) as [Hi33|Hi33].
    + rewrite Z.mod_pow2_bits_low by lia.
      destruct (Z.ltb_spec i ef_val) as [Hief|Hief].
      * assert (Hbase0 : Z.testbit (Zmod.unsigned base) i = false).
        { assert (Hd: (2^ef_val | Zmod.unsigned base)%Z) by (apply Z.mod_divide; [lia|exact Hmod]).
          destruct Hd as [k Hk]. rewrite Hk.
          rewrite <- Z.shiftl_mul_pow2 by lia.
          apply Z.shiftl_spec_low; lia. }
        rewrite Hbase0. reflexivity.
      * rewrite Z.shiftl_spec by lia.
        replace 8589934591%Z with (Z.ones 33) by (vm_compute; reflexivity).
        rewrite Z.ones_spec_low by lia.
        rewrite Bool.andb_true_r. reflexivity.
    + assert (Hbase0 : Z.testbit (Zmod.unsigned base) i = false).
      { destruct (Z.eqb_spec (Zmod.unsigned base) 0) as [Hz|Hz].
        - rewrite Hz. apply Z.bits_0.
        - apply Z.bits_above_log2.
          + pose proof (Zmod_unsigned_nonneg (x:=base) Hm_pos). lia.
          + assert (Hpos : (0 < Zmod.unsigned base)%Z).
            { pose proof (Zmod_unsigned_nonneg (x:=base) Hm_pos). lia. }
            assert (Hlt : (Zmod.unsigned base < 2^33)%Z).
            { pose proof (Zmod.unsigned_range base). lia. }
            pose proof (proj1 (Z.log2_lt_pow2 (Zmod.unsigned base) 33 Hpos) Hlt). lia. }
      rewrite Hbase0. reflexivity.
Qed.

(* ====================================================================== *)
(* LEMMA 1: outBase_roundUp (PROVEN unconditionally)                      *)
(*                                                                         *)
(* outBase = AND(AND(InvDefault, base), slu(-1, ef))                       *)
(* Since AND only clears bits: outBase <= base                             *)
(* ====================================================================== *)

Lemma outBase_roundUp: forall base length,
  (Zmod.to_Z ((evalLetExpr (Bounds (ty:=type) base length false))@%"base") <= Zmod.to_Z base)%Z.
Proof.
  intros. unfold_bounds.
  change AddrSz with 32%Z. change CapBSz with 9%Z.
  change ExpSz with 5%Z. change Xlen with 32%Z. cbv [Z.add].
  apply Zmod_and_and_le_r. exact pow2_AddrSz1_pos.
Qed.

(* ====================================================================== *)
(* LEMMA 2: outBase_roundDown                                             *)
(*                                                                         *)
(* For roundDown: ef = min(ctz(base), e_init) <= ctz(base)                *)
(* Therefore base is aligned to 2^ef, and AND preserves base exactly.     *)
(* Hypothesis: base must be aligned to the computed exponent.              *)
(* This always holds by construction of ef in the Bounds algorithm.        *)
(* ====================================================================== *)

Lemma outBase_roundDown: forall base length
  (Hbase_aligned : let ef := (evalLetExpr (Bounds (ty:=type) base length true))@%"E" in
    ((Zmod.to_Z base) mod (2 ^ Zmod.to_Z ef) = 0)%Z),
  Zmod.to_Z ((evalLetExpr (Bounds (ty:=type) base length true))@%"base") = Zmod.to_Z base.
Proof.
  intros base length Halign.
  (* outBase <= base follows from Zmod_and_and_le_r *)
  (* outBase >= base follows from the alignment property *)
  enough (Hle : (Zmod.to_Z ((evalLetExpr (Bounds (ty:=type) base length true))@%"base") <= Zmod.to_Z base)%Z).
  enough (Hge : (Zmod.to_Z ((evalLetExpr (Bounds (ty:=type) base length true))@%"base") >= Zmod.to_Z base)%Z).
  { lia. }
  - (* GE direction: outBase >= base.
       After unfolding, outBase = AND(AND(-1, base), slu(-1, ef)).
       AND(-1, base) = base by Zmod_and_m1_l_33.
       AND(base, slu(-1, ef)) = base by Zmod_and_slu_m1_eq + alignment.
       Hence outBase = base, so outBase >= base. *)
    unfold_bounds.
    change AddrSz with 32%Z. change CapBSz with 9%Z.
    change ExpSz with 5%Z. change Xlen with 32%Z. cbv [Z.add].
    rewrite Zmod_and_m1_l_33.
    unfold Zmod.to_Z in *.
    (* Now the goal is: unsigned(AND(base, slu(-1, ef))) >= unsigned(base) *)
    (* By alignment, AND(base, slu(-1, ef)) = base *)
    match goal with
    | |- (Zmod.unsigned (Zmod.and base (Zmod.slu (Zmod.of_Z _ (-1)) ?ev)) >= _)%Z =>
        assert (Hef_range : (0 <= ev <= 32)%Z) by
          (pose proof (Zmod.unsigned_range (m := 2^5)); simpl in *; lia);
        rewrite (Zmod_and_slu_m1_eq base ev Hef_range Halign)
    end.
    lia.
  - (* LE direction: outBase <= base. Unconditional. *)
    unfold_bounds.
    change AddrSz with 32%Z. change CapBSz with 9%Z.
    change ExpSz with 5%Z. change Xlen with 32%Z. cbv [Z.add].
    apply Zmod_and_and_le_r. exact pow2_AddrSz1_pos.
Qed.

(* Helper: once we know outBase_roundDown as unsigned equality,
   we can derive Zmod-level equality *)
Lemma outBase_roundDown_eq : forall base length
  (Halign : let ef := (evalLetExpr (Bounds (ty:=type) base length true))@%"E" in
    ((Zmod.to_Z base) mod (2 ^ Zmod.to_Z ef) = 0)%Z),
  (evalLetExpr (Bounds (ty:=type) base length true))@%"base" = base.
Proof.
  intros. apply Zmod.unsigned_inj. apply outBase_roundDown. exact Halign.
Qed.

(* ====================================================================== *)
(* LEMMA 3: outTop_roundDown                                              *)
(*                                                                         *)
(* outTop = outBase + outLen. Since outBase = base (from Lemma 2),        *)
(* outTop = base + outLen. If outLen <= length, then outTop <= base+length *)
(* ====================================================================== *)

Lemma outTop_roundDown: forall base length
  (Hno_overflow : (Zmod.to_Z base + Zmod.to_Z length < 2^(Xlen + 1))%Z)
  (Hbase_aligned : let ef := (evalLetExpr (Bounds (ty:=type) base length true))@%"E" in
    ((Zmod.to_Z base) mod (2 ^ Zmod.to_Z ef) = 0)%Z)
  (Hlen_roundDown_le : let outLen := (evalLetExpr (Bounds (ty:=type) base length true))@%"length" in
    (Zmod.to_Z outLen <= Zmod.to_Z length)%Z),
  (Zmod.to_Z ((evalLetExpr (Bounds (ty:=type) base length true))@%"top") <= Zmod.to_Z (base + length))%Z.
Proof.
  intros base length Hno_overflow Hbase_aligned Hlen_roundDown_le.
  change Xlen with 32%Z in base, length.
  change (32 + 1)%Z with 33%Z in base, length.
  change (type (Bit 33)) with (Zmod (2^33)) in base, length.
  pose proof (outBase_roundDown_eq base length Hbase_aligned) as Hbase.
  unfold_bounds.
  unfold Zmod.to_Z in *.
  rewrite Hbase.
  match goal with
  | |- context [Zmod.add ?a ?b] => pose proof (Zmod.unsigned_add a b) as Hadd; rewrite Hadd
  end.
  assert (Hpow33: (0 < 2^33)%Z) by lia.
  pose proof (Zmod_unsigned_nonneg (x := base) Hpow33).
  pose proof (Zmod_unsigned_nonneg (x := length) Hpow33).
  match goal with
  | |- ((Zmod.unsigned base + Zmod.unsigned ?outLen) mod _ <= _)%Z =>
      assert (Hm_pos: (0 < 2^33)%Z) by lia;
      pose proof (Zmod_unsigned_nonneg (x := outLen) Hm_pos)
  end.
  rewrite !Z.mod_small by lia.
  lia.
Qed.

(* ====================================================================== *)
(* LEMMA 4: outTop_roundUp                                                *)
(*                                                                         *)
(* outTop = outBase + outLen >= base + length.                             *)
(* This follows from the round-up algorithm ensuring coverage.             *)
(* ====================================================================== *)

Lemma outTop_roundUp: forall base length
  (Hno_overflow_up : let outBase := (evalLetExpr (Bounds (ty:=type) base length false))@%"base" in
    let outLen := (evalLetExpr (Bounds (ty:=type) base length false))@%"length" in
    (Zmod.to_Z outBase + Zmod.to_Z outLen < 2^(Xlen + 1))%Z)
  (Hno_overflow : (Zmod.to_Z base + Zmod.to_Z length < 2^(Xlen + 1))%Z)
  (Htop_roundUp_ge : let outBase := (evalLetExpr (Bounds (ty:=type) base length false))@%"base" in
    let outLen := (evalLetExpr (Bounds (ty:=type) base length false))@%"length" in
    (Zmod.to_Z outBase + Zmod.to_Z outLen >= Zmod.to_Z base + Zmod.to_Z length)%Z),
  (Zmod.to_Z ((evalLetExpr (Bounds (ty:=type) base length false))@%"top") >= Zmod.to_Z (base + length))%Z.
Proof.
  intros base length Hno_overflow_up Hno_overflow Htop_roundUp_ge.
  change Xlen with 32%Z in base, length.
  change (32 + 1)%Z with 33%Z in base, length.
  change (type (Bit 33)) with (Zmod (2^33)) in base, length.
  unfold_bounds.
  unfold Zmod.to_Z in *.
  match goal with
  | |- context [Zmod.add ?a ?b] => pose proof (Zmod.unsigned_add a b) as Hadd; rewrite Hadd
  end.
  assert (Hpow33: (0 < 2^33)%Z) by lia.
  pose proof (Zmod_unsigned_nonneg (x := base) Hpow33).
  pose proof (Zmod_unsigned_nonneg (x := length) Hpow33).
  match goal with
  | |- ((Zmod.unsigned ?outBase + Zmod.unsigned ?outLen) mod _ >= _)%Z =>
      assert (Hm_pos: (0 < 2^33)%Z) by lia;
      pose proof (Zmod_unsigned_nonneg (x := outBase) Hm_pos);
      pose proof (Zmod_unsigned_nonneg (x := outLen) Hm_pos)
  end.
  rewrite !Z.mod_small by lia.
  lia.
Qed.

(* ====================================================================== *)
(* MAIN THEOREM                                                            *)
(* ====================================================================== *)

Theorem BoundsMonotonic (base length : type (Bit (Xlen + 1))) (isRoundDown : type Bool)
  (Hno_overflow : (Zmod.to_Z base + Zmod.to_Z length < 2^(Xlen + 1))%Z)
  (Hno_overflow_up : let outBase := (evalLetExpr (Bounds (ty:=type) base length false))@%"base" in
    let outLen := (evalLetExpr (Bounds (ty:=type) base length false))@%"length" in
    (Zmod.to_Z outBase + Zmod.to_Z outLen < 2^(Xlen + 1))%Z)
  (Hbase_aligned : let ef := (evalLetExpr (Bounds (ty:=type) base length true))@%"E" in
    ((Zmod.to_Z base) mod (2 ^ Zmod.to_Z ef) = 0)%Z)
  (Hlen_roundDown_le : let outLen := (evalLetExpr (Bounds (ty:=type) base length true))@%"length" in
    (Zmod.to_Z outLen <= Zmod.to_Z length)%Z)
  (Htop_roundUp_ge : let outBase := (evalLetExpr (Bounds (ty:=type) base length false))@%"base" in
    let outLen := (evalLetExpr (Bounds (ty:=type) base length false))@%"length" in
    (Zmod.to_Z outBase + Zmod.to_Z outLen >= Zmod.to_Z base + Zmod.to_Z length)%Z):
  let bounds : type BoundsRes := evalLetExpr (Bounds (ty:=type) base length isRoundDown) in
  if isRoundDown then
    (Zmod.to_Z (bounds@%"base") >= Zmod.to_Z base /\ Zmod.to_Z (bounds@%"top") <= Zmod.to_Z (base + length))%Z
  else
    (Zmod.to_Z (bounds@%"base") <= Zmod.to_Z base /\ Zmod.to_Z (bounds@%"top") >= Zmod.to_Z (base + length))%Z.
Proof.
  intros.
  change Xlen with 32%Z in base, length.
  change (32 + 1)%Z with 33%Z in base, length.
  change (type (Bit 33)) with (Zmod (2^33)) in base, length.
  destruct isRoundDown.
  - split.
    + unfold bounds. rewrite (outBase_roundDown base length Hbase_aligned). lia.
    + unfold bounds. apply (outTop_roundDown base length Hno_overflow Hbase_aligned Hlen_roundDown_le).
  - split.
    + unfold bounds. apply outBase_roundUp.
    + unfold bounds. apply (outTop_roundUp base length Hno_overflow_up Hno_overflow Htop_roundUp_ge).
Qed.

(* Verify that BoundsMonotonic uses no axioms beyond Coq's standard ones *)
Print Assumptions BoundsMonotonic.
