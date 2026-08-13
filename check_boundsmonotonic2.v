From Stdlib Require Import List String Ascii ZArith Znumtheory Zmod Lia Bool.
From Guru Require Import Library Syntax Semantics Notations.
From Cheriot Require Import SpecDefines AluLatest.

Local Open Scope guru_scope.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition my_addr : type Addr := Zmod.of_Z _ 4294967286.
Definition my_length : type Addr := Zmod.of_Z _ 20.
Definition my_cap : type Cap := getDefault Cap.

Definition ecap_val := evalLetExpr (DecodeCap my_cap my_addr).
Definition bounds_val := evalLetExpr (Bounds my_addr my_length false).

Lemma bounds_top_value : Zmod.to_Z (bounds_val@%"top") = 4294967306.
Proof. vm_compute. reflexivity. Qed.

Lemma ecap_top_value : Zmod.to_Z (ecap_val@%"top") = 4294966784.
Proof. vm_compute. reflexivity. Qed.

Lemma concl_false : ~ (Zmod.to_Z (bounds_val@%"top") <= Zmod.to_Z (ecap_val@%"top")).
Proof. rewrite bounds_top_value, ecap_top_value. lia. Qed.

Lemma hyp1 : Zmod.to_Z my_addr >= Zmod.to_Z (ecap_val@%"base").
Proof. vm_compute. discriminate. Qed.

Lemma hyp2 : Zmod.to_Z (my_addr + my_length) <= Zmod.to_Z (ecap_val@%"top").
Proof. vm_compute. discriminate. Qed.

(* BoundsMonotonic => False, using change instead of simpl *)
Lemma BoundsMonotonic_implies_False :
  (forall cap addr base length isRoundDown,
    let ecap : type ECap := evalLetExpr (DecodeCap cap addr) in
    let bounds : type BoundsRes := evalLetExpr (Bounds base length isRoundDown) in
    (Zmod.to_Z base >= Zmod.to_Z (ecap@%"base") /\ Zmod.to_Z (base + length) <= Zmod.to_Z (ecap@%"top")) ->
    (Zmod.to_Z (bounds@%"base") >= Zmod.to_Z (ecap@%"base") /\ Zmod.to_Z (bounds@%"top") <= Zmod.to_Z (ecap@%"top")
    )) ->
  False.
Proof.
  intros HBM.
  assert (Hhyp: Zmod.to_Z my_addr >= Zmod.to_Z (ecap_val@%"base") /\
                Zmod.to_Z (my_addr + my_length) <= Zmod.to_Z (ecap_val@%"top")).
  { split; [exact hyp1 | exact hyp2]. }
  pose proof (HBM my_cap my_addr my_addr my_length false Hhyp) as [_ Htop].
  exact (concl_false Htop).
Qed.
