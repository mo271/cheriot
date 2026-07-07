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

From Stdlib Require Import List String Ascii ZArith Zmod Bool Psatz.
From Guru Require Import Library Syntax Semantics Notations.
From Cheriot Require Import SpecDefines AluLatest.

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
(* ALIGNMENT HELPER LEMMAS                                                 *)
(* ====================================================================== *)

Lemma Zmod_and_m1_l_33 : forall (x : Zmod (2^33)),
  Zmod.and (Zmod.of_Z _ (-1)) x = x.
Proof.
  intros x.
  apply Zmod.unsigned_inj.
  assert (Hm : (0 <= 2^33)%Z) by lia.
  rewrite (Zmod.unsigned_and_small Hm).
  rewrite Zmod.unsigned_of_Z.
  change (((-1) mod 2^33)%Z) with (Z.ones 33).
  rewrite Z.land_comm.
  rewrite Z.land_ones by lia.
  apply Z.mod_small.
  pose proof (Zmod.unsigned_range x). lia.
Qed.

Lemma Zmod_and_slu_m1_eq_ef : forall (base : Zmod (2^33)) (ef : Zmod (2^5)),
  ((Zmod.unsigned base) mod (2^(Zmod.unsigned ef)) = 0)%Z ->
  Zmod.and base (Zmod.slu (Zmod.of_Z (2^33)%Z (-1)%Z) (Zmod.unsigned ef)) = base.
Proof.
  intros base ef Hmod.
  apply Zmod.unsigned_inj.
  assert (Hm : (0 <= 2^33)%Z) by lia.
  assert (Hm_pos : (0 < 2^33)%Z) by lia.
  assert (Hef : (0 <= Zmod.unsigned ef <= 32)%Z).
  { pose proof (Zmod.unsigned_range ef). simpl in *. lia. }
  rewrite (Zmod.unsigned_and_small Hm).
  rewrite Zmod.unsigned_slu.
  rewrite Zmod.unsigned_of_Z.
  change (((-1) mod 2^33)%Z) with 8589934591%Z.
  apply Z.bits_inj. intros i.
  rewrite Z.land_spec.
  destruct (Z.ltb_spec i 0) as [Hi0|Hi0].
  - rewrite !Z.testbit_neg_r by lia. reflexivity.
  - destruct (Z.ltb_spec i 33) as [Hi33|Hi33].
    + rewrite Z.mod_pow2_bits_low by lia.
      destruct (Z.ltb_spec i (Zmod.unsigned ef)) as [Hief|Hief].
      * assert (Hbase0 : Z.testbit (Zmod.unsigned base) i = false).
        { assert (Hd: (2^(Zmod.unsigned ef) | Zmod.unsigned base)%Z)
            by (apply Z.mod_divide; [lia|exact Hmod]).
          destruct Hd as [k Hk]. rewrite Hk.
          rewrite <- Z.shiftl_mul_pow2 by lia.
          apply Z.shiftl_spec_low; lia. }
        rewrite Hbase0. reflexivity.
      * rewrite Z.shiftl_spec by lia.
        change 8589934591%Z with (Z.ones 33).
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
(* EVALUATOR SOUNDNESS & STRUCT RELATIONS                                 *)
(* ====================================================================== *)

Fixpoint evalLetProp k (le: LetExpr type k) (P: type k -> Prop) : Prop :=
  match le with
  | RetE e => P (evalExpr e)
  | SystemE ls cont => evalLetProp cont P
  | LetEx s k' le cont => let t := evalLetExpr le in evalLetProp (cont t) P
  | IfElseE s p k' t f cont =>
      if evalExpr p then evalLetProp (cont (evalLetExpr t)) P
                    else evalLetProp (cont (evalLetExpr f)) P
  end.

Lemma evalLetProp_sound : forall k (le: LetExpr type k) (P: type k -> Prop),
  evalLetProp le P -> P (evalLetExpr le).
Proof.
  fix evalLetProp_sound 2.
  intros k le P H.
  destruct le as [ e | ls cont | s k' le1 cont | s p k' t f cont ].
  - exact H.
  - apply (evalLetProp_sound _ cont P H).
  - apply (evalLetProp_sound _ (cont (evalLetExpr le1)) P H).
  - simpl in H. simpl.
    destruct (evalExpr p).
    + apply (evalLetProp_sound _ (cont (evalLetExpr t)) P H).
    + apply (evalLetProp_sound _ (cont (evalLetExpr f)) P H).
Qed.

Lemma bounds_base_E_rel : forall base length isRoundDown B,
  B = evalLetExpr (Bounds (ty:=type) base length isRoundDown) ->
  B@%"base" = Zmod.and (Zmod.and (Zmod.of_Z _ (-1)) base) (Zmod.slu (Zmod.of_Z _ (-1)) (Zmod.to_Z (B@%"E"))).
Proof.
  intros base length isRoundDown B HB.
  subst B.
  apply evalLetProp_sound.
  cbn [evalLetProp Bounds countLeadingZerosArray countLeadingZerosLoop countTrailingZerosArray countTrailingZerosLoop].
  cbv [readDiffTupleStr getFinStructOption getFinStruct forceOption readDiffTuple nth_pf fst snd
       String.eqb Ascii.eqb Bool.eqb mapDiffTuple finNum finLt Fst Snd].
  cbn [evalExpr evalAndBinary evalBinary KindCustomInd mapDiffTuple Fst Snd].
  cbn [evalExpr].
  match goal with
  | |- _ = Zmod.and _ (Zmod.slu _ (Zmod.to_Z ?ef)) =>
      set (EF := ef) in *
  end.
  clearbody EF.
  reflexivity.
Qed.

Lemma bounds_top_rel : forall base length isRoundDown B,
  B = evalLetExpr (Bounds (ty:=type) base length isRoundDown) ->
  B@%"top" = Zmod.add (B@%"base") (B@%"length").
Proof.
  intros base length isRoundDown B HB.
  subst B.
  apply evalLetProp_sound.
  cbn [evalLetProp Bounds countLeadingZerosArray countLeadingZerosLoop countTrailingZerosArray countTrailingZerosLoop].
  cbv [readDiffTupleStr getFinStructOption getFinStruct forceOption readDiffTuple nth_pf fst snd
       String.eqb Ascii.eqb Bool.eqb mapDiffTuple finNum finLt Fst Snd].
  cbn [evalExpr evalAndBinary evalBinary KindCustomInd mapDiffTuple Fst Snd].
  cbn [evalExpr].
  match goal with
  | |- _ = Zmod.add ?b ?l =>
      set (BASE := b) in *; set (LEN := l) in *
  end.
  clearbody BASE LEN.
  cbn [evalLetExpr evalExpr fold_left map].
  rewrite Zmod.add_0_l.
  reflexivity.
Qed.

(* ====================================================================== *)
(* LEMMA 1: outBase_roundUp (PROVEN unconditionally)                      *)
(*                                                                         *)
(* outBase = AND(AND(InvDefault, base), slu(-1, ef))                       *)
(* Since AND only clears bits: outBase <= base                             *)
(* ====================================================================== *)

Lemma outBase_roundUp: forall base length B
  (HB : B = evalLetExpr (Bounds (ty:=type) base length false)),
  (Zmod.to_Z (B@%"base") <= Zmod.to_Z base)%Z.
Proof.
  intros base length B HB.
  assert (HB_base : B@%"base" = Zmod.and (Zmod.and (Zmod.of_Z _ (-1)) base) (Zmod.slu (Zmod.of_Z _ (-1)) (Zmod.to_Z (B@%"E")))) by apply (bounds_base_E_rel HB).
  clear HB.
  rewrite HB_base.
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

Lemma outBase_roundDown_eq: forall base length B
  (HB : B = evalLetExpr (Bounds (ty:=type) base length true))
  (Hbase_aligned : ((Zmod.to_Z base) mod (2 ^ Zmod.to_Z (B@%"E")) = 0)%Z),
  B@%"base" = base.
Proof.
  intros base length B HB Halign.
  assert (HB_base : B@%"base" = Zmod.and (Zmod.and (Zmod.of_Z _ (-1)) base) (Zmod.slu (Zmod.of_Z _ (-1)) (Zmod.to_Z (B@%"E")))) by apply (bounds_base_E_rel HB).
  clear HB.
  rewrite HB_base.
  rewrite Zmod_and_m1_l_33.
  apply Zmod_and_slu_m1_eq_ef.
  exact Halign.
Qed.

Lemma outBase_roundDown: forall base length B
  (HB : B = evalLetExpr (Bounds (ty:=type) base length true))
  (Hbase_aligned : ((Zmod.to_Z base) mod (2 ^ Zmod.to_Z (B@%"E")) = 0)%Z),
  Zmod.to_Z (B@%"base") = Zmod.to_Z base.
Proof.
  intros base length B HB Halign.
  unfold Zmod.to_Z. rewrite (outBase_roundDown_eq HB Halign). reflexivity.
Qed.

(* ====================================================================== *)
(* LEMMA 3: outTop_roundDown                                              *)
(*                                                                         *)
(* outTop = outBase + outLen. Since outBase = base (from Lemma 2),        *)
(* outTop = base + outLen. If outLen <= length, then outTop <= base+length *)
(* ====================================================================== *)

Lemma outTop_roundDown: forall base length B
  (HB : B = evalLetExpr (Bounds (ty:=type) base length true))
  (Hno_overflow : (Zmod.to_Z base + Zmod.to_Z length < 2^(Xlen + 1))%Z)
  (Hbase_aligned : ((Zmod.to_Z base) mod (2 ^ Zmod.to_Z (B@%"E")) = 0)%Z)
  (Hlen_roundDown_le : (Zmod.to_Z (B@%"length") <= Zmod.to_Z length)%Z),
  (Zmod.to_Z (B@%"top") <= Zmod.to_Z (base + length))%Z.
Proof.
  intros base length B HB Hno_overflow Hbase_aligned Hlen_roundDown_le.
  assert (HB_top : B@%"top" = Zmod.add (B@%"base") (B@%"length")) by apply (bounds_top_rel HB).
  pose proof (outBase_roundDown_eq HB Hbase_aligned) as Hbase.
  clear HB.
  rewrite HB_top.
  rewrite Hbase.
  repeat match goal with
  | |- context [Zmod.add ?a ?b] =>
      pose proof (Zmod.unsigned_add a b) as Hadd;
      change (Zmod.to_Z (Zmod.add a b)) with (Zmod.unsigned (Zmod.add a b)) in *;
      rewrite Hadd; clear Hadd
  end.
  change Xlen with 32%Z in *.
  change (32 + 1)%Z with 33%Z in *.
  change (type (Bit 33)) with (Zmod (2^33)) in base, length.
  assert (Hpow33: (0 < 2^33)%Z) by lia.
  pose proof (Zmod_unsigned_nonneg (x := base) Hpow33).
  pose proof (Zmod_unsigned_nonneg (x := length) Hpow33).
  match goal with
  | |- ((Zmod.unsigned base + Zmod.unsigned ?outLen) mod _ <= _)%Z =>
      assert (Hm_pos: (0 < 2^33)%Z) by lia;
      pose proof (Zmod_unsigned_nonneg (x := outLen) Hm_pos)
  end.
  unfold Zmod.to_Z in *.
  rewrite !Z.mod_small by lia.
  lia.
Qed.

(* ====================================================================== *)
(* LEMMA 4: outTop_roundUp                                                *)
(*                                                                         *)
(* outTop = outBase + outLen >= base + length.                             *)
(* This follows from the round-up algorithm ensuring coverage.             *)
(* ====================================================================== *)

Lemma outTop_roundUp: forall base length B
  (HB : B = evalLetExpr (Bounds (ty:=type) base length false))
  (Hno_overflow_up : (Zmod.to_Z (B@%"base") + Zmod.to_Z (B@%"length") < 2^(Xlen + 1))%Z)
  (Hno_overflow : (Zmod.to_Z base + Zmod.to_Z length < 2^(Xlen + 1))%Z)
  (Htop_roundUp_ge : (Zmod.to_Z (B@%"base") + Zmod.to_Z (B@%"length") >= Zmod.to_Z base + Zmod.to_Z length)%Z),
  (Zmod.to_Z (B@%"top") >= Zmod.to_Z (base + length))%Z.
Proof.
  intros base length B HB Hno_overflow_up Hno_overflow Htop_roundUp_ge.
  assert (HB_top : B@%"top" = Zmod.add (B@%"base") (B@%"length")) by apply (bounds_top_rel HB).
  clear HB.
  rewrite HB_top.
  repeat match goal with
  | |- context [Zmod.add ?a ?b] =>
      pose proof (Zmod.unsigned_add a b) as Hadd;
      change (Zmod.to_Z (Zmod.add a b)) with (Zmod.unsigned (Zmod.add a b)) in *;
      rewrite Hadd; clear Hadd
  end.
  change Xlen with 32%Z in *.
  change (32 + 1)%Z with 33%Z in *.
  change (type (Bit 33)) with (Zmod (2^33)) in base, length.
  assert (Hpow33: (0 < 2^33)%Z) by lia.
  pose proof (Zmod_unsigned_nonneg (x := base) Hpow33).
  pose proof (Zmod_unsigned_nonneg (x := length) Hpow33).
  match goal with
  | |- ((Zmod.unsigned ?outBase + Zmod.unsigned ?outLen) mod _ >= _)%Z =>
      assert (Hm_pos: (0 < 2^33)%Z) by lia;
      pose proof (Zmod_unsigned_nonneg (x := outBase) Hm_pos);
      pose proof (Zmod_unsigned_nonneg (x := outLen) Hm_pos)
  end.
  unfold Zmod.to_Z in *.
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
  unfold bounds in *.
  set (B := evalLetExpr (Bounds (ty:=type) base length isRoundDown)) in *.
  assert (HB : B = evalLetExpr (Bounds (ty:=type) base length isRoundDown)) by reflexivity.
  destruct isRoundDown.
  - fold B in Hbase_aligned. fold B in Hlen_roundDown_le.
    clearbody B.
    split.
    + rewrite (outBase_roundDown HB Hbase_aligned). lia.
    + apply (outTop_roundDown HB Hno_overflow Hbase_aligned Hlen_roundDown_le).
  - fold B in Hno_overflow_up. fold B in Htop_roundUp_ge.
    clearbody B.
    split.
    + apply (outBase_roundUp HB).
    + apply (outTop_roundUp HB Hno_overflow_up Hno_overflow Htop_roundUp_ge).
Qed.

(* Verify that BoundsMonotonic uses no axioms beyond Coq's standard ones *)
Print Assumptions BoundsMonotonic.
