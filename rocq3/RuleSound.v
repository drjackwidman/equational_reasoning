(** * RuleSound.v
    Soundness of the rewriting rules (R1)–(R24) of [Rewriting.v].

    A rule l ⟶ r is sound when, for every instance whose left-hand side is
    a well-formed 2-cell, the right-hand side is a well-formed 2-cell and
    l == r is provable.

    Results:

      [R1_ok] … [R24_ok]
          one lemma for each rule.

      [rule_sound]
          every rule other than (R14), (R17), (R18) is sound.

      [R14_ok], [R17_ok], [R18_ok]
          these three are sound for an instance once one more boundary
          equation is given: src α == tgt γ for (R14), and src ε == tgt δ
          for (R17) and (R18). The well-formed left-hand side gives that
          equation only after a 1-cell is cancelled from a composite, for
          example src α · tgt δ == tgt γ · tgt δ for (R14).

      [rule_sound_cancel]
          all rules are sound if composition of 1-cells is cancellative
          ([lcancel], [rcancel]). Cancellation holds in a free category.
          It is not proved in this development.

      [raw_step_unsound]
          the statements above are for a rule applied to a 2-cell. Read
          on raw terms, (R11) also applies to 1-cells id x · id x with x
          a 0-cell, and gives id (x · x), which is not well-formed.

    Method. [ap a b] says that a and b are well-formed 2-cells and
    a == b. The laws of a 2-category are stated for [ap] with one
    well-formedness premise each, and congruence for [ap] derives the
    well-formedness of the new term. A proof is then a chain of [ap]
    steps. *)

Require Import Arith Lia.
Require Import Syntax Presented.
Require Rewriting.

Module RuleSoundF (G : GEN) (B : BDY G).
Include Rewriting.RewritingF G B.

Notation "a ∘ b" := (comp 1 a b) (at level 40, left associativity).
Notation "a · b" := (comp 0 a b) (at level 40, left associativity).

(** ** §1 Inversion and boundaries. *)

Lemma inv_v : forall a b,
  wf (a ∘ b) 2 -> wf a 2 /\ wf b 2 /\ src a == tgt b.
Proof.
  intros a b W. destruct (wf_comp_inv _ _ _ _ W) as (Ha & Hb & _ & E).
  split; [exact Ha | split; [exact Hb | exact E]].
Qed.

Lemma inv_h : forall a b,
  wf (a · b) 2 -> wf a 2 /\ wf b 2 /\ src (src a) == tgt (tgt b).
Proof.
  intros a b W. destruct (wf_comp_inv _ _ _ _ W) as (Ha & Hb & _ & E).
  split; [exact Ha | split; [exact Hb | exact E]].
Qed.

Lemma inv_id : forall a n, wf (id a) (S n) -> wf a n.
Proof. intros a n W. inversion W; subst. assumption. Qed.

Lemma inv_src : forall a n, wf (src a) n -> wf a (S n).
Proof. intros a n W. inversion W; subst. assumption. Qed.

Lemma inv_tgt : forall a n, wf (tgt a) n -> wf a (S n).
Proof. intros a n W. inversion W; subst. assumption. Qed.

Lemma sv : forall a b, wf (a ∘ b) 2 -> src (a ∘ b) == src b.
Proof. intros a b W. exact (IC5 b a 1 W). Qed.

Lemma tv : forall a b, wf (a ∘ b) 2 -> tgt (a ∘ b) == tgt a.
Proof. intros a b W. exact (IC6 b a 1 W). Qed.

Lemma s1h : forall f g, wf (f · g) 1 -> src (f · g) == src g.
Proof. intros f g W. exact (IC5 g f 0 W). Qed.

Lemma t1h : forall f g, wf (f · g) 1 -> tgt (f · g) == tgt f.
Proof. intros f g W. exact (IC6 g f 0 W). Qed.

Lemma wf_ssh : forall a b, wf (a · b) 2 -> wf (src a · src b) 1.
Proof.
  intros a b W. destruct (inv_h _ _ W) as (Ha & Hb & E).
  apply wf_h1; [wfs | wfs |].
  tr (tgt (tgt b)); [exact E |]. sy. apply (IC2 b 2 Hb). lia.
Qed.

Lemma wf_tth : forall a b, wf (a · b) 2 -> wf (tgt a · tgt b) 1.
Proof.
  intros a b W. destruct (inv_h _ _ W) as (Ha & Hb & E).
  apply wf_h1; [wfs | wfs |].
  tr (src (src a)); [| exact E]. sy. apply (IC1 a 2 Ha). lia.
Qed.

Lemma ss_h : forall a b, wf (a · b) 2 -> src (src (a · b)) == src (src b).
Proof.
  intros a b W. tr (src (src a · src b)).
  - apply (E5_src _ _ 0 (src_h a b W)); [wfs | apply wf_ssh; exact W].
  - apply s1h. apply wf_ssh. exact W.
Qed.

Lemma tt_h : forall a b, wf (a · b) 2 -> tgt (tgt (a · b)) == tgt (tgt a).
Proof.
  intros a b W. tr (tgt (tgt a · tgt b)).
  - apply (E6_tgt _ _ 0 (tgt_h a b W)); [wfs | apply wf_tth; exact W].
  - apply t1h. apply wf_tth. exact W.
Qed.

Lemma ss_v : forall a b, wf (a ∘ b) 2 -> src (src (a ∘ b)) == src (src b).
Proof.
  intros a b W. destruct (inv_v _ _ W) as (Ha & Hb & _).
  apply (E5_src _ _ 0 (sv a b W)); wfs.
Qed.

Lemma tt_v : forall a b, wf (a ∘ b) 2 -> tgt (tgt (a ∘ b)) == tgt (tgt a).
Proof.
  intros a b W. destruct (inv_v _ _ W) as (Ha & Hb & _).
  apply (E6_tgt _ _ 0 (tv a b W)); wfs.
Qed.

Lemma ss_of_v : forall a b,
  wf a 2 -> wf b 2 -> src a == tgt b -> src (src a) == src (src b).
Proof.
  intros a b Ha Hb E. tr (src (tgt b)).
  - apply (E5_src _ _ 0 E); wfs.
  - sy. apply (IC1 b 2 Hb). lia.
Qed.

Lemma tt_of_v : forall a b,
  wf a 2 -> wf b 2 -> src a == tgt b -> tgt (tgt a) == tgt (tgt b).
Proof.
  intros a b Ha Hb E. tr (tgt (src a)).
  - sy. apply (IC2 a 2 Ha). lia.
  - apply (E6_tgt _ _ 0 E); wfs.
Qed.

(** ** §2 Equality of well-formed 2-cells. *)

Definition ap (a b : Term) : Prop := wf a 2 /\ wf b 2 /\ a == b.

Lemma ap_refl : forall a, wf a 2 -> ap a a.
Proof. intros a W. split; [exact W | split; [exact W | apply E1_refl]]. Qed.

Lemma ap_sym : forall a b, ap a b -> ap b a.
Proof. intros a b (Wa & Wb & E). split; [exact Wb | split; [exact Wa | sy; exact E]]. Qed.

Lemma ap_tr : forall a b c, ap a b -> (wf b 2 -> ap b c) -> ap a c.
Proof.
  intros a b c (Wa & Wb & E) F. destruct (F Wb) as (_ & Wc & E').
  split; [exact Wa | split; [exact Wc | exact (E3_trans _ _ _ E E')]].
Qed.

Lemma cong_v : forall a a' b b',
  wf (a ∘ b) 2 -> (wf a 2 -> ap a a') -> (wf b 2 -> ap b b') ->
  ap (a ∘ b) (a' ∘ b').
Proof.
  intros a a' b b' W Fa Fb. destruct (inv_v _ _ W) as (Ha & Hb & E).
  destruct (Fa Ha) as (_ & Wa' & Ea). destruct (Fb Hb) as (_ & Wb' & Eb).
  assert (W' : wf (a' ∘ b') 2).
  { apply wf_v; [exact Wa' | exact Wb' |].
    tr (src a); [sy; apply (E5_src _ _ 1 Ea Ha Wa') |].
    tr (tgt b); [exact E | apply (E6_tgt _ _ 1 Eb Hb Wb')]. }
  split; [exact W | split; [exact W' | exact (E7_comp _ _ _ _ 1 2 Ea Eb W W')]].
Qed.

Lemma cong_h : forall a a' b b',
  wf (a · b) 2 -> (wf a 2 -> ap a a') -> (wf b 2 -> ap b b') ->
  ap (a · b) (a' · b').
Proof.
  intros a a' b b' W Fa Fb. destruct (inv_h _ _ W) as (Ha & Hb & E).
  destruct (Fa Ha) as (_ & Wa' & Ea). destruct (Fb Hb) as (_ & Wb' & Eb).
  assert (W' : wf (a' · b') 2).
  { apply wf_h; [exact Wa' | exact Wb' |].
    tr (src (src a)).
    { sy. apply (E5_src _ _ 0); [apply (E5_src _ _ 1 Ea Ha Wa') | wfs | wfs]. }
    tr (tgt (tgt b)); [exact E |].
    apply (E6_tgt _ _ 0); [apply (E6_tgt _ _ 1 Eb Hb Wb') | wfs | wfs]. }
  split; [exact W | split; [exact W' | exact (E7_comp _ _ _ _ 0 2 Ea Eb W W')]].
Qed.

(** ** §3 The laws, each with one well-formedness premise. *)

Lemma unitr : forall a, wf a 2 -> ap (a ∘ id (src a)) a.
Proof.
  intros a Ha.
  assert (W : wf (a ∘ id (src a)) 2).
  { apply wf_v; [exact Ha | wfs |]. sy. apply (IC4 (src a) 1). wfs. }
  split; [exact W | split; [exact Ha |]].
  exact (IC11 a 1 2 Ha ltac:(lia) W).
Qed.

Lemma unitl : forall a, wf a 2 -> ap (id (tgt a) ∘ a) a.
Proof.
  intros a Ha.
  assert (W : wf (id (tgt a) ∘ a) 2).
  { apply wf_v; [wfs | exact Ha |]. apply (IC3 (tgt a) 1). wfs. }
  split; [exact W | split; [exact Ha |]].
  exact (IC12 a 1 2 Ha ltac:(lia) W).
Qed.

Lemma hunitr : forall a, wf a 2 -> ap (a · id (id (src (src a)))) a.
Proof.
  intros a Ha.
  assert (W : wf (a · id (id (src (src a)))) 2).
  { apply wf_h; [exact Ha | wfs |]. sy. apply (tt_id (src (src a)) 0). wfs. }
  split; [exact W | split; [exact Ha |]].
  exact (IC11 a 0 2 Ha ltac:(lia) W).
Qed.

Lemma hunitl : forall a, wf a 2 -> ap (id (id (tgt (tgt a))) · a) a.
Proof.
  intros a Ha.
  assert (W : wf (id (id (tgt (tgt a))) · a) 2).
  { apply wf_h; [wfs | exact Ha |]. apply (ss_id (tgt (tgt a)) 0). wfs. }
  split; [exact W | split; [exact Ha |]].
  exact (IC12 a 0 2 Ha ltac:(lia) W).
Qed.

Lemma assoc_v : forall a b c,
  wf ((a ∘ b) ∘ c) 2 -> ap ((a ∘ b) ∘ c) (a ∘ (b ∘ c)).
Proof.
  intros a b c W. destruct (inv_v _ _ W) as (Wab & Hc & E1).
  destruct (inv_v _ _ Wab) as (Ha & Hb & E2).
  assert (Wbc : wf (b ∘ c) 2).
  { apply wf_v; [exact Hb | exact Hc |].
    tr (src (a ∘ b)); [sy; apply sv; exact Wab | exact E1]. }
  assert (W' : wf (a ∘ (b ∘ c)) 2).
  { apply wf_v; [exact Ha | exact Wbc |].
    tr (tgt b); [exact E2 | sy; apply tv; exact Wbc]. }
  split; [exact W | split; [exact W' | exact (IC9 a b c 1 2 W W')]].
Qed.

Lemma assoc_v_rev : forall a b c,
  wf (a ∘ (b ∘ c)) 2 -> ap (a ∘ (b ∘ c)) ((a ∘ b) ∘ c).
Proof.
  intros a b c W. destruct (inv_v _ _ W) as (Ha & Wbc & E1).
  destruct (inv_v _ _ Wbc) as (Hb & Hc & E2).
  assert (Wab : wf (a ∘ b) 2).
  { apply wf_v; [exact Ha | exact Hb |].
    tr (tgt (b ∘ c)); [exact E1 | apply tv; exact Wbc]. }
  assert (W' : wf ((a ∘ b) ∘ c) 2).
  { apply wf_v; [exact Wab | exact Hc |].
    tr (src b); [apply sv; exact Wab | exact E2]. }
  split; [exact W | split; [exact W' | sy; exact (IC9 a b c 1 2 W' W)]].
Qed.

Lemma assoc_h : forall a b c,
  wf ((a · b) · c) 2 -> ap ((a · b) · c) (a · (b · c)).
Proof.
  intros a b c W. destruct (inv_h _ _ W) as (Wab & Hc & E1).
  destruct (inv_h _ _ Wab) as (Ha & Hb & E2).
  assert (Wbc : wf (b · c) 2).
  { apply wf_h; [exact Hb | exact Hc |].
    tr (src (src (a · b))); [sy; apply ss_h; exact Wab | exact E1]. }
  assert (W' : wf (a · (b · c)) 2).
  { apply wf_h; [exact Ha | exact Wbc |].
    tr (tgt (tgt b)); [exact E2 | sy; apply tt_h; exact Wbc]. }
  split; [exact W | split; [exact W' | exact (IC9 a b c 0 2 W W')]].
Qed.

Lemma assoc_h_rev : forall a b c,
  wf (a · (b · c)) 2 -> ap (a · (b · c)) ((a · b) · c).
Proof.
  intros a b c W. destruct (inv_h _ _ W) as (Ha & Wbc & E1).
  destruct (inv_h _ _ Wbc) as (Hb & Hc & E2).
  assert (Wab : wf (a · b) 2).
  { apply wf_h; [exact Ha | exact Hb |].
    tr (tgt (tgt (b · c))); [exact E1 | apply tt_h; exact Wbc]. }
  assert (W' : wf ((a · b) · c) 2).
  { apply wf_h; [exact Wab | exact Hc |].
    tr (src (src b)); [apply ss_h; exact Wab | exact E2]. }
  split; [exact W | split; [exact W' | sy; exact (IC9 a b c 0 2 W' W)]].
Qed.

Lemma exch : forall a b c d,
  wf ((a ∘ b) · (c ∘ d)) 2 -> ap ((a ∘ b) · (c ∘ d)) ((a · c) ∘ (b · d)).
Proof.
  intros a b c d W. destruct (inv_h _ _ W) as (Wab & Wcd & E0).
  destruct (inv_v _ _ Wab) as (Ha & Hb & Eab).
  destruct (inv_v _ _ Wcd) as (Hc & Hd & Ecd).
  assert (P1 := ss_of_v a b Ha Hb Eab).
  assert (P2 := ss_v a b Wab).
  assert (P3 := tt_v c d Wcd).
  assert (P4 := tt_of_v c d Hc Hd Ecd).
  assert (Wac : wf (a · c) 2).
  { apply wf_h; [exact Ha | exact Hc |].
    tr (src (src b)); [exact P1 |].
    tr (src (src (a ∘ b))); [sy; exact P2 |].
    tr (tgt (tgt (c ∘ d))); [exact E0 | exact P3]. }
  assert (Wbd : wf (b · d) 2).
  { apply wf_h; [exact Hb | exact Hd |].
    tr (src (src (a ∘ b))); [sy; exact P2 |].
    tr (tgt (tgt (c ∘ d))); [exact E0 |].
    tr (tgt (tgt c)); [exact P3 | exact P4]. }
  assert (W' := wf_vhh a c b d Wac Wbd Eab Ecd).
  split; [exact W | split; [exact W' | exact (R8_sound a b c d W W')]].
Qed.

Lemma exch_rev : forall a b c d,
  wf ((a · c) ∘ (b · d)) 2 -> src a == tgt b -> src c == tgt d ->
  ap ((a · c) ∘ (b · d)) ((a ∘ b) · (c ∘ d)).
Proof.
  intros a b c d W Eab Ecd. destruct (inv_v _ _ W) as (Wac & Wbd & _).
  destruct (inv_h _ _ Wac) as (Ha & Hc & Eac).
  destruct (inv_h _ _ Wbd) as (Hb & Hd & Ebd).
  assert (Wab : wf (a ∘ b) 2) by (apply wf_v; assumption).
  assert (Wcd : wf (c ∘ d) 2) by (apply wf_v; assumption).
  assert (W' : wf ((a ∘ b) · (c ∘ d)) 2).
  { apply wf_h; [exact Wab | exact Wcd |].
    tr (src (src b)); [apply ss_v; exact Wab |].
    tr (tgt (tgt d)); [exact Ebd |].
    tr (tgt (tgt c)); [sy; exact (tt_of_v c d Hc Hd Ecd) |].
    sy. apply tt_v. exact Wcd. }
  split; [exact W | split; [exact W' | sy; exact (R8_sound a b c d W' W)]].
Qed.

Lemma idcomp : forall f g,
  wf (id f · id g) 2 -> ap (id f · id g) (id (f · g)).
Proof.
  intros f g W. destruct (inv_h _ _ W) as (Wf & Wg & E).
  assert (Hf := inv_id _ _ Wf). assert (Hg := inv_id _ _ Wg).
  assert (Efg : src f == tgt g).
  { tr (src (src (id f))).
    { sy. apply (E5_src _ _ 0); [apply (IC3 f 1 Hf) | wfs | exact Hf]. }
    tr (tgt (tgt (id g))); [exact E |].
    apply (E6_tgt _ _ 0); [apply (IC4 g 1 Hg) | wfs | exact Hg]. }
  assert (Wfg := wf_h1 f g Hf Hg Efg).
  split; [exact W | split; [apply wf_id; exact Wfg |]].
  sy. apply (IC13 g f 0 1 Wfg). lia.
Qed.

(** ** §4 The rules. *)

Lemma R1_ok : forall a b c,
  wf ((a ∘ b) ∘ c) 2 -> ap ((a ∘ b) ∘ c) (a ∘ (b ∘ c)).
Proof. exact assoc_v. Qed.

(** (R2). (R3) is the same rule for 1-cells; see [R3_ok]. *)
Lemma R2_ok : forall a b c,
  wf ((a · b) · c) 2 -> ap ((a · b) · c) (a · (b · c)).
Proof. exact assoc_h. Qed.

Lemma R3_ok : forall f g h,
  wf ((f · g) · h) 1 -> wf (f · (g · h)) 1 /\ (f · g) · h == f · (g · h).
Proof.
  intros f g h W.
  destruct (wf_comp_inv _ _ _ _ W) as (Wfg & Hh & _ & E1).
  destruct (wf_comp_inv _ _ _ _ Wfg) as (Hf & Hg & _ & E2).
  change (src (f · g) == tgt h) in E1. change (src f == tgt g) in E2.
  assert (Wgh : wf (g · h) 1).
  { apply wf_h1; [exact Hg | exact Hh |].
    tr (src (f · g)); [sy; apply s1h; exact Wfg | exact E1]. }
  assert (W' : wf (f · (g · h)) 1).
  { apply wf_h1; [exact Hf | exact Wgh |].
    tr (tgt g); [exact E2 | sy; apply t1h; exact Wgh]. }
  split; [exact W' | exact (IC9 f g h 0 1 W W')].
Qed.

Lemma R4_ok : forall a, wf (a ∘ id (src a)) 2 -> ap (a ∘ id (src a)) a.
Proof. intros a W. destruct (inv_v _ _ W) as (Ha & _). apply unitr. exact Ha. Qed.

Lemma R5_ok : forall a, wf (id (tgt a) ∘ a) 2 -> ap (id (tgt a) ∘ a) a.
Proof. intros a W. destruct (inv_v _ _ W) as (_ & Ha & _). apply unitl. exact Ha. Qed.

Lemma R6_ok : forall a,
  wf (id (id (tgt (tgt a))) · a) 2 -> ap (id (id (tgt (tgt a))) · a) a.
Proof. intros a W. destruct (inv_h _ _ W) as (_ & Ha & _). apply hunitl. exact Ha. Qed.

Lemma R7_ok : forall a,
  wf (a · id (id (src (src a)))) 2 -> ap (a · id (id (src (src a)))) a.
Proof. intros a W. destruct (inv_h _ _ W) as (Ha & _). apply hunitr. exact Ha. Qed.

Lemma R8_ok : forall a b c d,
  wf ((a ∘ b) · (c ∘ d)) 2 -> ap ((a ∘ b) · (c ∘ d)) ((a · c) ∘ (b · d)).
Proof. exact exch. Qed.

Lemma R9_ok : forall a b c,
  wf ((a ∘ b) · c) 2 -> ap ((a ∘ b) · c) ((a · c) ∘ (b · id (src c))).
Proof.
  intros a b c W.
  apply (ap_tr _ ((a ∘ b) · (c ∘ id (src c)))).
  - apply cong_h; [exact W | apply ap_refl |].
    intro Hc. apply ap_sym. apply unitr. exact Hc.
  - apply exch.
Qed.

Lemma R10_ok : forall a b c,
  wf (a · (b ∘ c)) 2 -> ap (a · (b ∘ c)) ((a · b) ∘ (id (src a) · c)).
Proof.
  intros a b c W.
  apply (ap_tr _ ((a ∘ id (src a)) · (b ∘ c))).
  - apply cong_h; [exact W | | apply ap_refl].
    intro Ha. apply ap_sym. apply unitr. exact Ha.
  - apply exch.
Qed.

Lemma R11_ok : forall f g,
  wf (id f · id g) 2 -> ap (id f · id g) (id (f · g)).
Proof. exact idcomp. Qed.

Lemma R12_ok : forall a c,
  wf ((a · id (tgt c)) ∘ (id (src a) · c)) 2 ->
  ap ((a · id (tgt c)) ∘ (id (src a) · c)) (a · c).
Proof.
  intros a c W. destruct (inv_v _ _ W) as (W1 & W2 & _).
  destruct (inv_h _ _ W1) as (Ha & _). destruct (inv_h _ _ W2) as (_ & Hc & _).
  apply (ap_tr _ ((a ∘ id (src a)) · (id (tgt c) ∘ c))).
  - apply exch_rev; [exact W | |].
    + sy. apply (IC4 (src a) 1). wfs.
    + apply (IC3 (tgt c) 1). wfs.
  - intro W3. apply cong_h; [exact W3 | |]; intros _.
    + apply unitr. exact Ha.
    + apply unitl. exact Hc.
Qed.

Lemma R13_ok : forall b c,
  wf ((id (tgt b) · c) ∘ (b · id (src c))) 2 ->
  ap ((id (tgt b) · c) ∘ (b · id (src c))) (b · c).
Proof.
  intros b c W. destruct (inv_v _ _ W) as (W1 & W2 & _).
  destruct (inv_h _ _ W1) as (_ & Hc & _). destruct (inv_h _ _ W2) as (Hb & _).
  apply (ap_tr _ ((id (tgt b) ∘ b) · (c ∘ id (src c)))).
  - apply exch_rev; [exact W | |].
    + apply (IC3 (tgt b) 1). wfs.
    + sy. apply (IC4 (src c) 1). wfs.
  - intro W3. apply cong_h; [exact W3 | |]; intros _.
    + apply unitl. exact Hb.
    + apply unitr. exact Hc.
Qed.

(** (R14) with the extra equation src α == tgt γ. *)
Lemma R14_ok : forall a c d,
  wf ((a · id (tgt d)) ∘ (c · d)) 2 -> src a == tgt c ->
  ap ((a · id (tgt d)) ∘ (c · d)) ((a · d) ∘ (c · id (src d))).
Proof.
  intros a c d W Eac. destruct (inv_v _ _ W) as (_ & W2 & _).
  destruct (inv_h _ _ W2) as (_ & Hd & _).
  apply (ap_tr _ ((a ∘ c) · (id (tgt d) ∘ d))).
  { apply exch_rev; [exact W | exact Eac |]. apply (IC3 (tgt d) 1). wfs. }
  intro W3. apply (ap_tr _ ((a ∘ c) · d)).
  { apply cong_h; [exact W3 | apply ap_refl |]. intros _. apply unitl. exact Hd. }
  intro W4. apply (ap_tr _ ((a ∘ c) · (d ∘ id (src d)))).
  { apply cong_h; [exact W4 | apply ap_refl |].
    intros _. apply ap_sym. apply unitr. exact Hd. }
  apply exch.
Qed.

Lemma R15_ok : forall a c e,
  wf ((a · id (tgt c)) ∘ ((id (src a) · c) ∘ e)) 2 ->
  ap ((a · id (tgt c)) ∘ ((id (src a) · c) ∘ e)) ((a · c) ∘ e).
Proof.
  intros a c e W.
  apply (ap_tr _ (((a · id (tgt c)) ∘ (id (src a) · c)) ∘ e)).
  - apply assoc_v_rev. exact W.
  - intro W1. apply cong_v; [exact W1 | apply R12_ok | apply ap_refl].
Qed.

Lemma R16_ok : forall b c e,
  wf ((id (tgt b) · c) ∘ ((b · id (src c)) ∘ e)) 2 ->
  ap ((id (tgt b) · c) ∘ ((b · id (src c)) ∘ e)) ((b · c) ∘ e).
Proof.
  intros b c e W.
  apply (ap_tr _ (((id (tgt b) · c) ∘ (b · id (src c))) ∘ e)).
  - apply assoc_v_rev. exact W.
  - intro W1. apply cong_v; [exact W1 | apply R13_ok | apply ap_refl].
Qed.

(** (R17) with the extra equation src ε == tgt δ. *)
Lemma R17_ok : forall a c d e,
  wf ((a · (id (tgt c) · e)) ∘ (id (src a) · (c · d))) 2 -> src e == tgt d ->
  ap ((a · (id (tgt c) · e)) ∘ (id (src a) · (c · d))) ((a · c) · (e ∘ d)).
Proof.
  intros a c d e W Eed. destruct (inv_v _ _ W) as (W1 & W2 & _).
  destruct (inv_h _ _ W1) as (Ha & W11 & E1).
  destruct (inv_h _ _ W11) as (Wi & He & E2).
  destruct (inv_h _ _ W2) as (_ & Wcd & _).
  destruct (inv_h _ _ Wcd) as (Hc & Hd & E3).
  assert (Wed : wf (e ∘ d) 2) by (apply wf_v; assumption).
  assert (Wac : wf (a · c) 2).
  { apply wf_h; [exact Ha | exact Hc |].
    tr (tgt (tgt (id (tgt c) · e))); [exact E1 |].
    tr (tgt (tgt (id (tgt c)))); [apply tt_h; exact W11 |].
    apply (E6_tgt _ _ 0); [apply (IC4 (tgt c) 1) | |]; wfs. }
  assert (W' : wf ((a · c) · (e ∘ d)) 2).
  { apply wf_h; [exact Wac | exact Wed |].
    tr (src (src c)); [apply ss_h; exact Wac |].
    tr (tgt (tgt e)); [| sy; apply tt_v; exact Wed].
    tr (src (src (id (tgt c)))); [| exact E2].
    sy. tr (src (tgt c)).
    - apply (E5_src _ _ 0); [apply (IC3 (tgt c) 1) | |]; wfs.
    - sy. apply (IC1 c 2 Hc). lia. }
  apply ap_sym.
  apply (ap_tr _ (a · (c · (e ∘ d)))).
  { apply assoc_h. exact W'. }
  intro W3. apply (ap_tr _ (a · ((id (tgt c) ∘ c) · (e ∘ d)))).
  { apply cong_h; [exact W3 | apply ap_refl |].
    intro W4. apply cong_h; [exact W4 | | apply ap_refl].
    intros _. apply ap_sym. apply unitl. exact Hc. }
  intro W5. apply (ap_tr _ (a · ((id (tgt c) · e) ∘ (c · d)))).
  { apply cong_h; [exact W5 | apply ap_refl | apply exch]. }
  intro W6. apply (ap_tr _ ((a ∘ id (src a)) · ((id (tgt c) · e) ∘ (c · d)))).
  { apply cong_h; [exact W6 | | apply ap_refl].
    intros _. apply ap_sym. apply unitr. exact Ha. }
  apply exch.
Qed.

(** (R18) with the extra equation src ε == tgt δ. *)
Lemma R18_ok : forall b c d e,
  wf ((id (tgt b) · (c · e)) ∘ (b · (id (src c) · d))) 2 -> src e == tgt d ->
  ap ((id (tgt b) · (c · e)) ∘ (b · (id (src c) · d))) ((b · c) · (e ∘ d)).
Proof.
  intros b c d e W Eed. destruct (inv_v _ _ W) as (W1 & W2 & _).
  destruct (inv_h _ _ W1) as (_ & Wce & _).
  destruct (inv_h _ _ Wce) as (Hc & He & E2).
  destruct (inv_h _ _ W2) as (Hb & W22 & E3).
  destruct (inv_h _ _ W22) as (Wi & Hd & _).
  assert (Wed : wf (e ∘ d) 2) by (apply wf_v; assumption).
  assert (Wbc : wf (b · c) 2).
  { apply wf_h; [exact Hb | exact Hc |].
    tr (tgt (tgt (id (src c) · d))); [exact E3 |].
    tr (tgt (tgt (id (src c)))); [apply tt_h; exact W22 |].
    tr (tgt (src c)).
    - apply (E6_tgt _ _ 0); [apply (IC4 (src c) 1) | |]; wfs.
    - apply (IC2 c 2 Hc). lia. }
  assert (W' : wf ((b · c) · (e ∘ d)) 2).
  { apply wf_h; [exact Wbc | exact Wed |].
    tr (src (src c)); [apply ss_h; exact Wbc |].
    tr (tgt (tgt e)); [exact E2 | sy; apply tt_v; exact Wed]. }
  apply ap_sym.
  apply (ap_tr _ (b · (c · (e ∘ d)))).
  { apply assoc_h. exact W'. }
  intro W3. apply (ap_tr _ (b · ((c ∘ id (src c)) · (e ∘ d)))).
  { apply cong_h; [exact W3 | apply ap_refl |].
    intro W4. apply cong_h; [exact W4 | | apply ap_refl].
    intros _. apply ap_sym. apply unitr. exact Hc. }
  intro W5. apply (ap_tr _ (b · ((c · e) ∘ (id (src c) · d)))).
  { apply cong_h; [exact W5 | apply ap_refl | apply exch]. }
  intro W6. apply (ap_tr _ ((id (tgt b) ∘ b) · ((c · e) ∘ (id (src c) · d)))).
  { apply cong_h; [exact W6 | | apply ap_refl].
    intros _. apply ap_sym. apply unitl. exact Hb. }
  apply exch.
Qed.

Lemma R19_ok : forall a c,
  wf (a ∘ (id (src a) ∘ c)) 2 -> ap (a ∘ (id (src a) ∘ c)) (a ∘ c).
Proof.
  intros a c W. destruct (inv_v _ _ W) as (Ha & _).
  apply (ap_tr _ ((a ∘ id (src a)) ∘ c)).
  - apply assoc_v_rev. exact W.
  - intro W1. apply cong_v; [exact W1 | | apply ap_refl].
    intros _. apply unitr. exact Ha.
Qed.

Lemma R20_ok : forall a c,
  wf (id (tgt a) ∘ (a ∘ c)) 2 -> ap (id (tgt a) ∘ (a ∘ c)) (a ∘ c).
Proof.
  intros a c W. destruct (inv_v _ _ W) as (_ & Wac & _).
  destruct (inv_v _ _ Wac) as (Ha & _).
  apply (ap_tr _ ((id (tgt a) ∘ a) ∘ c)).
  - apply assoc_v_rev. exact W.
  - intro W1. apply cong_v; [exact W1 | | apply ap_refl].
    intros _. apply unitl. exact Ha.
Qed.

Lemma R21_ok : forall a c,
  wf (a · (id (id (src (src a))) · c)) 2 ->
  ap (a · (id (id (src (src a))) · c)) (a · c).
Proof.
  intros a c W. destruct (inv_h _ _ W) as (Ha & _).
  apply (ap_tr _ ((a · id (id (src (src a)))) · c)).
  - apply assoc_h_rev. exact W.
  - intro W1. apply cong_h; [exact W1 | | apply ap_refl].
    intros _. apply hunitr. exact Ha.
Qed.

Lemma R22_ok : forall a c,
  wf (id (id (tgt (tgt a))) · (a · c)) 2 ->
  ap (id (id (tgt (tgt a))) · (a · c)) (a · c).
Proof.
  intros a c W. destruct (inv_h _ _ W) as (_ & Wac & _).
  destruct (inv_h _ _ Wac) as (Ha & _).
  apply (ap_tr _ ((id (id (tgt (tgt a))) · a) · c)).
  - apply assoc_h_rev. exact W.
  - intro W1. apply cong_h; [exact W1 | | apply ap_refl].
    intros _. apply hunitl. exact Ha.
Qed.

Lemma R23_ok : forall a c,
  wf (id (src a) · id (src c)) 2 ->
  ap (id (src a) · id (src c)) (id (src (a · c))).
Proof.
  intros a c W. destruct (inv_h _ _ W) as (Wi1 & Wi2 & E).
  assert (Ha := inv_src _ _ (inv_id _ _ Wi1)).
  assert (Hc := inv_src _ _ (inv_id _ _ Wi2)).
  assert (Wac : wf (a · c) 2).
  { apply wf_h; [exact Ha | exact Hc |].
    tr (src (src (id (src a)))).
    { sy. apply (E5_src _ _ 0); [apply (IC3 (src a) 1) | |]; wfs. }
    tr (tgt (tgt (id (src c)))); [exact E |].
    tr (tgt (src c)).
    - apply (E6_tgt _ _ 0); [apply (IC4 (src c) 1) | |]; wfs.
    - apply (IC2 c 2 Hc). lia. }
  apply (ap_tr _ (id (src a · src c))).
  - apply idcomp. exact W.
  - intro W1. split; [exact W1 | split; [wfs |]].
    apply E8_id. sy. apply src_h. exact Wac.
Qed.

Lemma R24_ok : forall a c,
  wf (id (tgt a) · id (tgt c)) 2 ->
  ap (id (tgt a) · id (tgt c)) (id (tgt (a · c))).
Proof.
  intros a c W. destruct (inv_h _ _ W) as (Wi1 & Wi2 & E).
  assert (Ha := inv_tgt _ _ (inv_id _ _ Wi1)).
  assert (Hc := inv_tgt _ _ (inv_id _ _ Wi2)).
  assert (Wac : wf (a · c) 2).
  { apply wf_h; [exact Ha | exact Hc |].
    tr (src (tgt a)); [apply (IC1 a 2 Ha); lia |].
    tr (src (src (id (tgt a)))).
    { sy. apply (E5_src _ _ 0); [apply (IC3 (tgt a) 1) | |]; wfs. }
    tr (tgt (tgt (id (tgt c)))); [exact E |].
    apply (E6_tgt _ _ 0); [apply (IC4 (tgt c) 1) | |]; wfs. }
  apply (ap_tr _ (id (tgt a · tgt c))).
  - apply idcomp. exact W.
  - intro W1. split; [exact W1 | split; [wfs |]].
    apply E8_id. sy. apply tgt_h. exact Wac.
Qed.

(** ** §5 All rules together. *)

(** The instances of (R14), (R17), (R18). *)
Inductive needs_cancel : Term -> Term -> Prop :=
| NC14 : forall a c d,
    needs_cancel ((a · id (tgt d)) ∘ (c · d)) ((a · d) ∘ (c · id (src d)))
| NC17 : forall a c d e,
    needs_cancel ((a · (id (tgt c) · e)) ∘ (id (src a) · (c · d)))
                 ((a · c) · (e ∘ d))
| NC18 : forall b c d e,
    needs_cancel ((id (tgt b) · (c · e)) ∘ (b · (id (src c) · d)))
                 ((b · c) · (e ∘ d)).

Theorem rule_sound : forall l r,
  rule l r -> ~ needs_cancel l r -> wf l 2 -> wf r 2 /\ l == r.
Proof.
  intros l r H N W.
  assert (A : ap l r); [| destruct A as (_ & Wr & E); split; assumption].
  destruct H.
  - apply R1_ok; exact W.
  - apply R2_ok; exact W.
  - apply R4_ok; exact W.
  - apply R5_ok; exact W.
  - apply R6_ok; exact W.
  - apply R7_ok; exact W.
  - apply R8_ok; exact W.
  - apply R9_ok; exact W.
  - apply R10_ok; exact W.
  - apply R11_ok; exact W.
  - apply R12_ok; exact W.
  - apply R13_ok; exact W.
  - exfalso. apply N. constructor.
  - apply R15_ok; exact W.
  - apply R16_ok; exact W.
  - exfalso. apply N. constructor.
  - exfalso. apply N. constructor.
  - apply R19_ok; exact W.
  - apply R20_ok; exact W.
  - apply R21_ok; exact W.
  - apply R22_ok; exact W.
  - apply R23_ok; exact W.
  - apply R24_ok; exact W.
Qed.

(** Cancellation for composition of 1-cells. *)
Definition lcancel : Prop :=
  forall p p' q r,
    wf (p · q) 1 -> wf (p' · r) 1 -> p == p' -> p · q == p' · r -> q == r.

Definition rcancel : Prop :=
  forall p q r r',
    wf (p · r) 1 -> wf (q · r') 1 -> r == r' -> p · r == q · r' -> p == q.

Lemma R14_side : rcancel -> forall a c d,
  wf ((a · id (tgt d)) ∘ (c · d)) 2 -> src a == tgt c.
Proof.
  intros RC a c d W. destruct (inv_v _ _ W) as (W1 & W2 & E).
  destruct (inv_h _ _ W2) as (_ & Hd & _).
  apply (RC (src a) (tgt c) (src (id (tgt d))) (tgt d)).
  - apply wf_ssh. exact W1.
  - apply wf_tth. exact W2.
  - apply (IC3 (tgt d) 1). wfs.
  - tr (src (a · id (tgt d))); [sy; apply src_h; exact W1 |].
    tr (tgt (c · d)); [exact E | apply tgt_h; exact W2].
Qed.

Lemma R17_side : lcancel -> forall a c d e,
  wf ((a · (id (tgt c) · e)) ∘ (id (src a) · (c · d))) 2 -> src e == tgt d.
Proof.
  intros LC a c d e W. destruct (inv_v _ _ W) as (W1 & W2 & E).
  destruct (inv_h _ _ W1) as (Ha & W11 & _).
  destruct (inv_h _ _ W2) as (_ & Wcd & _).
  destruct (inv_h _ _ Wcd) as (Hc & _).
  assert (XY : src (id (tgt c) · e) == tgt (c · d)).
  { apply (LC (src a) (tgt (id (src a)))).
    - apply wf_ssh. exact W1.
    - apply wf_tth. exact W2.
    - sy. apply (IC4 (src a) 1). wfs.
    - tr (src (a · (id (tgt c) · e))); [sy; apply src_h; exact W1 |].
      tr (tgt (id (src a) · (c · d))); [exact E | apply tgt_h; exact W2]. }
  apply (LC (src (id (tgt c))) (tgt c)).
  - apply wf_ssh. exact W11.
  - apply wf_tth. exact Wcd.
  - apply (IC3 (tgt c) 1). wfs.
  - tr (src (id (tgt c) · e)); [sy; apply src_h; exact W11 |].
    tr (tgt (c · d)); [exact XY | apply tgt_h; exact Wcd].
Qed.

Lemma R18_side : lcancel -> forall b c d e,
  wf ((id (tgt b) · (c · e)) ∘ (b · (id (src c) · d))) 2 -> src e == tgt d.
Proof.
  intros LC b c d e W. destruct (inv_v _ _ W) as (W1 & W2 & E).
  destruct (inv_h _ _ W1) as (_ & Wce & _).
  destruct (inv_h _ _ Wce) as (Hc & _).
  destruct (inv_h _ _ W2) as (Hb & W22 & _).
  assert (XY : src (c · e) == tgt (id (src c) · d)).
  { apply (LC (src (id (tgt b))) (tgt b)).
    - apply wf_ssh. exact W1.
    - apply wf_tth. exact W2.
    - apply (IC3 (tgt b) 1). wfs.
    - tr (src (id (tgt b) · (c · e))); [sy; apply src_h; exact W1 |].
      tr (tgt (b · (id (src c) · d))); [exact E | apply tgt_h; exact W2]. }
  apply (LC (src c) (tgt (id (src c)))).
  - apply wf_ssh. exact Wce.
  - apply wf_tth. exact W22.
  - sy. apply (IC4 (src c) 1). wfs.
  - tr (src (c · e)); [sy; apply src_h; exact Wce |].
    tr (tgt (id (src c) · d)); [exact XY | apply tgt_h; exact W22].
Qed.

Theorem rule_sound_cancel : lcancel -> rcancel ->
  forall l r, rule l r -> wf l 2 -> wf r 2 /\ l == r.
Proof.
  intros LC RC l r H W.
  assert (A : ap l r); [| destruct A as (_ & Wr & E); split; assumption].
  destruct H.
  - apply R1_ok; exact W.
  - apply R2_ok; exact W.
  - apply R4_ok; exact W.
  - apply R5_ok; exact W.
  - apply R6_ok; exact W.
  - apply R7_ok; exact W.
  - apply R8_ok; exact W.
  - apply R9_ok; exact W.
  - apply R10_ok; exact W.
  - apply R11_ok; exact W.
  - apply R12_ok; exact W.
  - apply R13_ok; exact W.
  - apply R14_ok; [exact W | exact (R14_side RC _ _ _ W)].
  - apply R15_ok; exact W.
  - apply R16_ok; exact W.
  - apply R17_ok; [exact W | exact (R17_side LC _ _ _ _ W)].
  - apply R18_ok; [exact W | exact (R18_side LC _ _ _ _ W)].
  - apply R19_ok; exact W.
  - apply R20_ok; exact W.
  - apply R21_ok; exact W.
  - apply R22_ok; exact W.
  - apply R23_ok; exact W.
  - apply R24_ok; exact W.
Qed.

(** The statements above are for a rule applied to a 2-cell. The relation
    [step] of [Rewriting.v] also applies a rule to a subterm of lower
    dimension, and there the rules read on raw terms are not all sound:
    see [raw_step_unsound] below. *)

End RuleSoundF.

(** Instance on the signature of the counterexample in [Rewriting.v]. *)
Module CxSound := RuleSoundF Rewriting.CxGen Rewriting.CxBdy.

(** (R11) applied to 1-cells. With x a 0-cell, id x · id x is a
    well-formed 1-cell. (R11) rewrites it to id (x · x), and x · x is not
    well-formed: 0-cells do not compose. So one [step] takes the
    well-formed 2-cell id (id x · id x) to a term that is not well-formed.
    The paper states (R11) for 1-cells f and g; the rule on raw terms
    needs that restriction. *)
Example raw_step_unsound :
  let X := CxSound.gen Rewriting.CxGen.x in
  CxSound.wf (CxSound.id (CxSound.comp 0 (CxSound.id X) (CxSound.id X))) 2 /\
  CxSound.step (CxSound.id (CxSound.comp 0 (CxSound.id X) (CxSound.id X)))
               (CxSound.id (CxSound.id (CxSound.comp 0 X X))) /\
  ~ CxSound.wf (CxSound.id (CxSound.id (CxSound.comp 0 X X))) 2.
Proof.
  intro X.
  assert (WX : CxSound.wf X 0) by exact (CxSound.wf_gen0 Rewriting.CxGen.x eq_refl).
  split; [| split].
  - apply CxSound.wf_id. apply CxSound.wf_comp.
    + apply CxSound.wf_id. exact WX.
    + apply CxSound.wf_id. exact WX.
    + lia.
    + apply (CxSound.E3_trans _ X).
      * exact (CxSound.IC3 X 0 WX).
      * apply CxSound.E2_sym. exact (CxSound.IC4 X 0 WX).
  - apply CxSound.rw_id. apply CxSound.rw_rule. apply CxSound.R11.
  - intro W. apply CxSound.inv_id in W. apply CxSound.inv_id in W.
    destruct (CxSound.wf_comp_inv _ _ _ _ W) as (_ & _ & Hk & _). lia.
Qed.

Print Assumptions CxSound.rule_sound.
Print Assumptions CxSound.rule_sound_cancel.
Print Assumptions raw_step_unsound.
