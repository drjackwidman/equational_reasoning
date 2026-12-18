(** * Rewriting.v
    The rewriting rules (R1)–(R24) of the paper's 2-category case, and a
    check of the theorem "The rewriting rules satisfy confluence".

    Result: the theorem fails for the rules as written. The term

        (id (tgt β) ∘ β) · (γ ∘ δ)

    is well-formed, and it rewrites to two different terms that no rule
    applies to:

        (id (tgt β) · γ) ∘ (β · δ)          by (R8)
        (β · γ) ∘ (id (src β) · δ)          by (R5), then (R10)

    The two results are provably equal in EqCat∞ ([two_normal_forms_equal]),
    so comparing normal forms of this system does not decide equality.

    Notation: [a ∘ b] is the paper's vertical composite, [comp 1 a b].
    [a · b] is the paper's juxtaposition (horizontal composite),
    [comp 0 a b]. The setting is [Presented.v]: generators with declared
    source and target, so that distinct generators can compose.

    Contents:
      §1  the rules, one-step rewriting, confluence
      §2  (R5), (R8), (R10) are provable equations between 2-cells
      §3  a signature with 2-cells β, γ, δ and the counterexample
      §4  a second failure: (R11) against (R23) *)

Require Import Arith Lia.
Require Import Syntax Presented.

Module RewritingF (G : GEN) (B : BDY G).
Include PresentedF G B.

Notation "a ∘ b" := (comp 1 a b) (at level 40, left associativity).
Notation "a · b" := (comp 0 a b) (at level 40, left associativity).

(** ** §1 The rules.
    Each constructor is the rule of the same number, read as a rule on raw
    terms. A variable that occurs twice on a left-hand side must be matched
    by the same term both times. (R2) and (R3) are the same rule on raw
    terms: (R2) is stated for 2-cells and (R3) for 1-cells. *)
Inductive rule : Term -> Term -> Prop :=
| R1  : forall a b c, rule ((a ∘ b) ∘ c) (a ∘ (b ∘ c))
| R2  : forall a b c, rule ((a · b) · c) (a · (b · c))
| R4  : forall a, rule (a ∘ id (src a)) a
| R5  : forall a, rule (id (tgt a) ∘ a) a
| R6  : forall a, rule (id (id (tgt (tgt a))) · a) a
| R7  : forall a, rule (a · id (id (src (src a)))) a
| R8  : forall a b c d, rule ((a ∘ b) · (c ∘ d)) ((a · c) ∘ (b · d))
| R9  : forall a b c, rule ((a ∘ b) · c) ((a · c) ∘ (b · id (src c)))
| R10 : forall a b c, rule (a · (b ∘ c)) ((a · b) ∘ (id (src a) · c))
| R11 : forall f g, rule (id f · id g) (id (f · g))
| R12 : forall a c, rule ((a · id (tgt c)) ∘ (id (src a) · c)) (a · c)
| R13 : forall b c, rule ((id (tgt b) · c) ∘ (b · id (src c))) (b · c)
| R14 : forall a c d,
    rule ((a · id (tgt d)) ∘ (c · d)) ((a · d) ∘ (c · id (src d)))
| R15 : forall a c e,
    rule ((a · id (tgt c)) ∘ ((id (src a) · c) ∘ e)) ((a · c) ∘ e)
| R16 : forall b c e,
    rule ((id (tgt b) · c) ∘ ((b · id (src c)) ∘ e)) ((b · c) ∘ e)
| R17 : forall a c d e,
    rule ((a · (id (tgt c) · e)) ∘ (id (src a) · (c · d)))
         ((a · c) · (e ∘ d))
| R18 : forall b c d e,
    rule ((id (tgt b) · (c · e)) ∘ (b · (id (src c) · d)))
         ((b · c) · (e ∘ d))
| R19 : forall a c, rule (a ∘ (id (src a) ∘ c)) (a ∘ c)
| R20 : forall a c, rule (id (tgt a) ∘ (a ∘ c)) (a ∘ c)
| R21 : forall a c, rule (a · (id (id (src (src a))) · c)) (a · c)
| R22 : forall a c, rule (id (id (tgt (tgt a))) · (a · c)) (a · c)
| R23 : forall a c, rule (id (src a) · id (src c)) (id (src (a · c)))
| R24 : forall a c, rule (id (tgt a) · id (tgt c)) (id (tgt (a · c))).

(** One step: a rule applied to any subterm. *)
Inductive step : Term -> Term -> Prop :=
| rw_rule : forall a b, rule a b -> step a b
| rw_src  : forall a a', step a a' -> step (src a) (src a')
| rw_tgt  : forall a a', step a a' -> step (tgt a) (tgt a')
| rw_id   : forall a a', step a a' -> step (id a) (id a')
| rw_l    : forall k a a' b, step a a' -> step (comp k a b) (comp k a' b)
| rw_r    : forall k a b b', step b b' -> step (comp k a b) (comp k a b').

(** Zero or more steps. *)
Inductive steps : Term -> Term -> Prop :=
| steps_refl : forall a, steps a a
| steps_cons : forall a b c, step a b -> steps b c -> steps a c.

(** A term is normal when no step leaves it. *)
Definition normal (a : Term) : Prop := forall b, ~ step a b.

Definition joinable (a b : Term) : Prop := exists c, steps a c /\ steps b c.

(** Confluence: any two terms reached from the same term can be rewritten
    to a common term. *)
Definition confluent : Prop :=
  forall t a b, steps t a -> steps t b -> joinable a b.

Lemma normal_steps : forall a c, normal a -> steps a c -> c = a.
Proof.
  intros a c N S. destruct S as [| a b c S1 _]; [reflexivity |].
  exfalso. exact (N b S1).
Qed.

(** Two different normal terms reached from one term refute confluence. *)
Lemma two_normal_forms_refute : forall t a b,
  steps t a -> steps t b -> normal a -> normal b -> a <> b -> ~ confluent.
Proof.
  intros t a b Sa Sb Na Nb Hab C.
  destruct (C t a b Sa Sb) as (c & Ca & Cb).
  apply Hab. rewrite <- (normal_steps a c Na Ca). exact (normal_steps b c Nb Cb).
Qed.

(** ** §2 Three of the rules as provable equations between 2-cells. *)

Lemma wf_comp_inv : forall k a b n,
  wf (comp k a b) n ->
  wf a n /\ wf b n /\ k < n /\ iter_src (n - k) a == iter_tgt (n - k) b.
Proof. intros k a b n W. inversion W; subst. repeat split; assumption. Qed.

Lemma wf_v : forall a b, wf a 2 -> wf b 2 -> src a == tgt b -> wf (a ∘ b) 2.
Proof. intros a b Ha Hb E. apply wf_comp; [exact Ha | exact Hb | lia | exact E]. Qed.

Lemma wf_h : forall a b,
  wf a 2 -> wf b 2 -> src (src a) == tgt (tgt b) -> wf (a · b) 2.
Proof. intros a b Ha Hb E. apply wf_comp; [exact Ha | exact Hb | lia | exact E]. Qed.

Lemma wf_h1 : forall a b, wf a 1 -> wf b 1 -> src a == tgt b -> wf (a · b) 1.
Proof. intros a b Ha Hb E. apply wf_comp; [exact Ha | exact Hb | lia | exact E]. Qed.

(** (R5): the left unit law for vertical composition. *)
Lemma R5_sound : forall a, wf (id (tgt a) ∘ a) 2 -> id (tgt a) ∘ a == a.
Proof.
  intros a W. destruct (wf_comp_inv _ _ _ _ W) as (_ & Ha & _ & _).
  exact (IC12 a 1 2 Ha ltac:(lia) W).
Qed.

(** (R8): exchange. *)
Lemma R8_sound : forall a b c d,
  wf ((a ∘ b) · (c ∘ d)) 2 -> wf ((a · c) ∘ (b · d)) 2 ->
  (a ∘ b) · (c ∘ d) == (a · c) ∘ (b · d).
Proof.
  intros a b c d WL WR. apply (IC10 a b c d 0 1 2 WL WR). discriminate.
Qed.

(** (R10): insert a vertical unit on the left factor, then exchange. *)
Lemma R10_sound : forall a b c,
  wf (a · (b ∘ c)) 2 -> wf ((a · b) ∘ (id (src a) · c)) 2 ->
  a · (b ∘ c) == (a · b) ∘ (id (src a) · c).
Proof.
  intros a b c WL WR.
  destruct (wf_comp_inv _ _ _ _ WL) as (Ha & Hbc & _ & Hbd).
  change (src (src a) == tgt (tgt (b ∘ c))) in Hbd.
  assert (W1 : wf (a ∘ id (src a)) 2).
  { apply wf_v; [exact Ha | wfs |]. sy. apply (IC4 (src a) 1). wfs. }
  assert (U : a ∘ id (src a) == a) by exact (IC11 a 1 2 Ha ltac:(lia) W1).
  assert (S1 : src (a ∘ id (src a)) == src a).
  { tr (src (id (src a))).
    - exact (IC5 (id (src a)) a 1 W1).
    - apply (IC3 (src a) 1). wfs. }
  assert (W2 : wf ((a ∘ id (src a)) · (b ∘ c)) 2).
  { apply wf_h; [exact W1 | exact Hbc |]. tr (src (src a)); [| exact Hbd].
    apply (E5_src _ _ 0 S1); wfs. }
  tr ((a ∘ id (src a)) · (b ∘ c)).
  - apply (E7_comp _ _ _ _ 0 2); [sy; exact U | apply E1_refl | exact WL | exact W2].
  - apply (IC10 a (id (src a)) b c 0 1 2 W2 WR). discriminate.
Qed.

(** Source and target of a horizontal composite of 2-cells. *)
Lemma src_h : forall a b, wf (a · b) 2 -> src (a · b) == src a · src b.
Proof. intros a b W. apply (IC7 b a 0 2 W). lia. Qed.

Lemma tgt_h : forall a b, wf (a · b) 2 -> tgt (a · b) == tgt a · tgt b.
Proof. intros a b W. apply (IC8 b a 0 2 W). lia. Qed.

(** A vertical composite of two horizontal composites is well-formed when
    the factors match pairwise. *)
Lemma wf_vhh : forall p q r s,
  wf (p · q) 2 -> wf (r · s) 2 -> src p == tgt r -> src q == tgt s ->
  wf ((p · q) ∘ (r · s)) 2.
Proof.
  intros p q r s Wpq Wrs E1 E2.
  destruct (wf_comp_inv _ _ _ _ Wpq) as (Hp & Hq & _ & Bpq).
  destruct (wf_comp_inv _ _ _ _ Wrs) as (Hr & Hs & _ & Brs).
  change (src (src p) == tgt (tgt q)) in Bpq.
  change (src (src r) == tgt (tgt s)) in Brs.
  assert (Wl : wf (src p · src q) 1).
  { apply wf_h1; [wfs | wfs |]. tr (tgt (tgt q)); [exact Bpq |].
    sy. apply (IC2 q 2 Hq). lia. }
  assert (Wr : wf (tgt r · tgt s) 1).
  { apply wf_h1; [wfs | wfs |]. tr (src (src r)); [| exact Brs].
    sy. apply (IC1 r 2 Hr). lia. }
  apply wf_v; [exact Wpq | exact Wrs |].
  tr (src p · src q); [apply src_h; exact Wpq |].
  tr (tgt r · tgt s); [| sy; apply tgt_h; exact Wrs].
  apply (E7_comp _ _ _ _ 0 1 E1 E2 Wl Wr).
Qed.

End RewritingF.

(** ** §3 The counterexample.
    0-cells x, y, z. 1-cells f, g : y → z and h, k, l : x → y.
    2-cells β : f ⇒ g, δ : h ⇒ k, γ : k ⇒ l. *)

Module CxGen <: GEN.
  Inductive G := x | y | z | f | g | h | k | l | beta | gamma | delta.
  Definition Generator := G.
  Definition gen_dim (c : G) : nat :=
    match c with
    | x | y | z => 0
    | f | g | h | k | l => 1
    | beta | gamma | delta => 2
    end.
  Definition Generator_eq_dec : forall g1 g2 : Generator, {g1 = g2} + {g1 <> g2}.
  Proof. decide equality. Defined.
End CxGen.

Module CxBdy <: BDY CxGen.
  Module Syn := SyntaxF CxGen.
  Definition gen_bd (c : CxGen.Generator) : option (Syn.Term * Syn.Term) :=
    match c with
    | CxGen.x | CxGen.y | CxGen.z => None
    | CxGen.f | CxGen.g => Some (Syn.gen CxGen.y, Syn.gen CxGen.z)
    | CxGen.h | CxGen.k | CxGen.l => Some (Syn.gen CxGen.x, Syn.gen CxGen.y)
    | CxGen.beta  => Some (Syn.gen CxGen.f, Syn.gen CxGen.g)
    | CxGen.delta => Some (Syn.gen CxGen.h, Syn.gen CxGen.k)
    | CxGen.gamma => Some (Syn.gen CxGen.k, Syn.gen CxGen.l)
    end.
End CxBdy.

Module Cx := RewritingF CxGen CxBdy.
Import Cx.

Notation X := (gen CxGen.x).
Notation Y := (gen CxGen.y).
Notation Z := (gen CxGen.z).
Notation F := (gen CxGen.f).
Notation Gg := (gen CxGen.g).
Notation H := (gen CxGen.h).
Notation K := (gen CxGen.k).
Notation L := (gen CxGen.l).
Notation be := (gen CxGen.beta).
Notation ga := (gen CxGen.gamma).
Notation de := (gen CxGen.delta).

(** The term, and its two results. *)
Definition cx_term : Term := (id (tgt be) ∘ be) · (ga ∘ de).
Definition cx_mid  : Term := be · (ga ∘ de).
Definition cx_nf1  : Term := (id (tgt be) · ga) ∘ (be · de).
Definition cx_nf2  : Term := (be · ga) ∘ (id (src be) · de).

(** *** Rewriting facts. *)

Lemma cx_reaches_nf1 : steps cx_term cx_nf1.
Proof.
  apply (steps_cons _ cx_nf1); [| apply steps_refl].
  apply rw_rule. apply R8.
Qed.

Lemma cx_reaches_nf2 : steps cx_term cx_nf2.
Proof.
  apply (steps_cons _ cx_mid).
  - apply rw_l. apply rw_rule. apply R5.
  - apply (steps_cons _ cx_nf2); [| apply steps_refl].
    apply rw_rule. apply R10.
Qed.

Ltac no_step :=
  repeat match goal with
  | S : step _ _ |- _ => inversion S; subst; clear S
  | R : rule _ _ |- _ => inversion R; subst; clear R
  end.

Lemma cx_nf1_normal : normal cx_nf1.
Proof. intros b S. unfold cx_nf1 in S. no_step. Qed.

Lemma cx_nf2_normal : normal cx_nf2.
Proof. intros b S. unfold cx_nf2 in S. no_step. Qed.

Lemma cx_nf_distinct : cx_nf1 <> cx_nf2.
Proof. unfold cx_nf1, cx_nf2. intro E. discriminate E. Qed.

(** The rules (R1)–(R24) are not confluent. *)
Theorem rules_not_confluent : ~ confluent.
Proof.
  exact (two_normal_forms_refute cx_term cx_nf1 cx_nf2
           cx_reaches_nf1 cx_reaches_nf2 cx_nf1_normal cx_nf2_normal
           cx_nf_distinct).
Qed.

(** *** The terms are well-formed 2-cells, and the two results are equal. *)

Lemma wf_X : wf X 0. Proof. exact (wf_gen0 CxGen.x eq_refl). Qed.
Lemma wf_Y : wf Y 0. Proof. exact (wf_gen0 CxGen.y eq_refl). Qed.
Lemma wf_Z : wf Z 0. Proof. exact (wf_gen0 CxGen.z eq_refl). Qed.

Lemma wf_F : wf F 1.
Proof. apply (wf_genB CxGen.f Y Z 0); try reflexivity; [exact wf_Y | exact wf_Z]. Qed.
Lemma wf_G : wf Gg 1.
Proof. apply (wf_genB CxGen.g Y Z 0); try reflexivity; [exact wf_Y | exact wf_Z]. Qed.
Lemma wf_H : wf H 1.
Proof. apply (wf_genB CxGen.h X Y 0); try reflexivity; [exact wf_X | exact wf_Y]. Qed.
Lemma wf_K : wf K 1.
Proof. apply (wf_genB CxGen.k X Y 0); try reflexivity; [exact wf_X | exact wf_Y]. Qed.
Lemma wf_L : wf L 1.
Proof. apply (wf_genB CxGen.l X Y 0); try reflexivity; [exact wf_X | exact wf_Y]. Qed.

Lemma wf_be : wf be 2.
Proof. apply (wf_genB CxGen.beta F Gg 1); try reflexivity; [exact wf_F | exact wf_G]. Qed.
Lemma wf_de : wf de 2.
Proof. apply (wf_genB CxGen.delta H K 1); try reflexivity; [exact wf_H | exact wf_K]. Qed.
Lemma wf_ga : wf ga 2.
Proof. apply (wf_genB CxGen.gamma K L 1); try reflexivity; [exact wf_K | exact wf_L]. Qed.

(** Declared boundaries. *)
Lemma s_F : src F == Y. Proof. exact (B_src CxGen.f Y Z 0 eq_refl wf_F). Qed.
Lemma s_G : src Gg == Y. Proof. exact (B_src CxGen.g Y Z 0 eq_refl wf_G). Qed.
Lemma t_K : tgt K == Y. Proof. exact (B_tgt CxGen.k X Y 0 eq_refl wf_K). Qed.
Lemma t_L : tgt L == Y. Proof. exact (B_tgt CxGen.l X Y 0 eq_refl wf_L). Qed.
Lemma s_be : src be == F. Proof. exact (B_src CxGen.beta F Gg 1 eq_refl wf_be). Qed.
Lemma t_be : tgt be == Gg. Proof. exact (B_tgt CxGen.beta F Gg 1 eq_refl wf_be). Qed.
Lemma t_de : tgt de == K. Proof. exact (B_tgt CxGen.delta H K 1 eq_refl wf_de). Qed.
Lemma s_ga : src ga == K. Proof. exact (B_src CxGen.gamma K L 1 eq_refl wf_ga). Qed.
Lemma t_ga : tgt ga == L. Proof. exact (B_tgt CxGen.gamma K L 1 eq_refl wf_ga). Qed.

(** The 0-cell in the middle is [Y] from both sides. *)
Lemma ss_be : src (src be) == Y.
Proof. tr (src F); [| exact s_F]. apply (E5_src _ _ 0 s_be); [wfs; exact wf_be | exact wf_F]. Qed.
Lemma st_be : src (tgt be) == Y.
Proof. tr (src Gg); [| exact s_G]. apply (E5_src _ _ 0 t_be); [wfs; exact wf_be | exact wf_G]. Qed.
Lemma tt_ga : tgt (tgt ga) == Y.
Proof. tr (tgt L); [| exact t_L]. apply (E6_tgt _ _ 0 t_ga); [wfs; exact wf_ga | exact wf_L]. Qed.
Lemma tt_de : tgt (tgt de) == Y.
Proof. tr (tgt K); [| exact t_K]. apply (E6_tgt _ _ 0 t_de); [wfs; exact wf_de | exact wf_K]. Qed.

Lemma wf_tbe : wf (tgt be) 1. Proof. apply wf_tgt. exact wf_be. Qed.
Lemma wf_sbe : wf (src be) 1. Proof. apply wf_src. exact wf_be. Qed.

Lemma ss_idt : src (src (id (tgt be))) == Y.
Proof.
  tr (src (tgt be)); [| exact st_be].
  apply (E5_src _ _ 0 (IC3 (tgt be) 1 wf_tbe)); [| exact wf_tbe].
  apply wf_src, wf_id, wf_tbe.
Qed.

Lemma ss_ids : src (src (id (src be))) == Y.
Proof.
  tr (src (src be)); [| exact ss_be].
  apply (E5_src _ _ 0 (IC3 (src be) 1 wf_sbe)); [| exact wf_sbe].
  apply wf_src, wf_id, wf_sbe.
Qed.

Lemma wf_unit_be : wf (id (tgt be) ∘ be) 2.
Proof.
  apply wf_v; [apply wf_id, wf_tbe | exact wf_be |].
  exact (IC3 (tgt be) 1 wf_tbe).
Qed.

Lemma wf_ga_de : wf (ga ∘ de) 2.
Proof.
  apply wf_v; [exact wf_ga | exact wf_de |]. tr (gen CxGen.k); [exact s_ga | sy; exact t_de].
Qed.

Lemma tt_ga_de : tgt (tgt (ga ∘ de)) == Y.
Proof.
  tr (tgt (tgt ga)); [| exact tt_ga].
  apply (E6_tgt _ _ 0 (IC6 de ga 1 wf_ga_de)).
  - apply wf_tgt. exact wf_ga_de.
  - apply wf_tgt. exact wf_ga.
Qed.

Lemma wf_cx_mid : wf cx_mid 2.
Proof.
  apply wf_h; [exact wf_be | exact wf_ga_de |].
  tr (gen CxGen.y); [exact ss_be | sy; exact tt_ga_de].
Qed.

Lemma wf_cx_term : wf cx_term 2.
Proof.
  apply wf_h; [exact wf_unit_be | exact wf_ga_de |].
  tr (gen CxGen.y); [| sy; exact tt_ga_de].
  tr (src (src be)); [| exact ss_be].
  apply (E5_src _ _ 0 (IC5 be (id (tgt be)) 1 wf_unit_be)).
  - apply wf_src. exact wf_unit_be.
  - exact wf_sbe.
Qed.

Lemma wf_cx_nf1 : wf cx_nf1 2.
Proof.
  apply wf_vhh.
  - apply wf_h; [apply wf_id, wf_tbe | exact wf_ga |].
    tr (gen CxGen.y); [exact ss_idt | sy; exact tt_ga].
  - apply wf_h; [exact wf_be | exact wf_de |].
    tr (gen CxGen.y); [exact ss_be | sy; exact tt_de].
  - exact (IC3 (tgt be) 1 wf_tbe).
  - tr (gen CxGen.k); [exact s_ga | sy; exact t_de].
Qed.

Lemma wf_cx_nf2 : wf cx_nf2 2.
Proof.
  apply wf_vhh.
  - apply wf_h; [exact wf_be | exact wf_ga |].
    tr (gen CxGen.y); [exact ss_be | sy; exact tt_ga].
  - apply wf_h; [apply wf_id, wf_sbe | exact wf_de |].
    tr (gen CxGen.y); [exact ss_ids | sy; exact tt_de].
  - sy. exact (IC4 (src be) 1 wf_sbe).
  - tr (gen CxGen.k); [exact s_ga | sy; exact t_de].
Qed.

(** Both results denote the cell that the term denotes. *)
Lemma cx_term_eq_nf1 : cx_term == cx_nf1.
Proof. exact (R8_sound _ _ _ _ wf_cx_term wf_cx_nf1). Qed.

Lemma cx_term_eq_nf2 : cx_term == cx_nf2.
Proof.
  tr cx_mid.
  - apply (E7_comp _ _ _ _ 0 2);
      [exact (R5_sound be wf_unit_be) | apply E1_refl | exact wf_cx_term | exact wf_cx_mid].
  - exact (R10_sound _ _ _ wf_cx_mid wf_cx_nf2).
Qed.

Theorem two_normal_forms_equal : cx_nf1 == cx_nf2.
Proof. tr cx_term; [sy; exact cx_term_eq_nf1 | exact cx_term_eq_nf2]. Qed.

(** The statement in one piece: a well-formed 2-cell with two different
    normal forms, both well-formed and both equal to it in EqCat∞. *)
Theorem confluence_counterexample :
  wf cx_term 2 /\
  steps cx_term cx_nf1 /\ steps cx_term cx_nf2 /\
  normal cx_nf1 /\ normal cx_nf2 /\ cx_nf1 <> cx_nf2 /\
  wf cx_nf1 2 /\ wf cx_nf2 2 /\ cx_nf1 == cx_nf2.
Proof.
  repeat split;
    [ exact wf_cx_term | exact cx_reaches_nf1 | exact cx_reaches_nf2
    | exact cx_nf1_normal | exact cx_nf2_normal | exact cx_nf_distinct
    | exact wf_cx_nf1 | exact wf_cx_nf2 | exact two_normal_forms_equal ].
Qed.

(** ** §4 A second failure: (R11) against (R23).
    [id (src β) · id (src γ)] matches both rules. (R11) gives
    [id (src β · src γ)] and (R23) gives [id (src (β · γ))]. No rule
    relates [src] of a composite to the composite of the sources. *)

Definition cx2_term : Term := id (src be) · id (src ga).
Definition cx2_nf1  : Term := id (src be · src ga).
Definition cx2_nf2  : Term := id (src (be · ga)).

Theorem second_counterexample :
  steps cx2_term cx2_nf1 /\ steps cx2_term cx2_nf2 /\
  normal cx2_nf1 /\ normal cx2_nf2 /\ cx2_nf1 <> cx2_nf2.
Proof.
  repeat split.
  - apply (steps_cons _ cx2_nf1); [| apply steps_refl]. apply rw_rule. apply R11.
  - apply (steps_cons _ cx2_nf2); [| apply steps_refl]. apply rw_rule. apply R23.
  - intros b S. unfold cx2_nf1 in S. no_step.
  - intros b S. unfold cx2_nf2 in S. no_step.
  - unfold cx2_nf1, cx2_nf2. intro E. discriminate E.
Qed.

Print Assumptions rules_not_confluent.
Print Assumptions confluence_counterexample.
Print Assumptions second_counterexample.
