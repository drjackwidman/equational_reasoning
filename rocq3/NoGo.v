(** * NoGo.v
    A limit on deciding equality by rewriting to normal form.

    Signature (from [EckmannHilton.v]): one 0-cell x and two 2-cells
    α, β : id x ⇒ id x. Eckmann–Hilton gives α · β == β · α.

    Let [sw] be the map on terms that exchanges α and β. Both generators
    have the same declared boundary, so a rewriting system whose rules do
    not name particular generators is unchanged by [sw].

    Results:

      [no_symmetric_form]
          no term N with sw N = N satisfies α · β == N.

      [no_uniform_rewriting]
          no relation [step] on terms is at once
            - unchanged by sw,
            - sound (a step from a well-formed 2-cell gives a well-formed
              2-cell provably equal to it),
            - normalizing (every well-formed 2-cell reaches a normal term),
            - complete (provably equal well-formed 2-cells have the same
              normal terms).

      [no_equivariant_normalizer]
          the same for a function nf : Term -> Term.

      [equal_cells_two_normal_forms]
          the result for the rules (R1)–(R24) of [Rewriting.v] as
          written: α · β and β · α are two different normal terms, and
          they are provably equal.

      [paper_step_sw]
          the rules (R1)–(R24) are unchanged by sw.

    [no_uniform_rewriting] and [no_equivariant_normalizer] are the results
    for any repaired rule set.

    What this does not say. It does not say equality is undecidable. It
    does not rule out a confluent rule set; it rules out one that is also
    normalizing and complete for equality. Rules that compare generator
    names (for example through a fixed order on generators) are not
    unchanged by sw and are outside its scope.

    Proof idea for [no_symmetric_form]. Count the occurrences of α and β
    in a 2-cell. The count [wt] below is invariant under provable equality.
    It is 2 on α · β. A term fixed by sw contains neither α nor β, so its
    count is 0. *)

Require Import Arith Lia.
Require Import Syntax Presented.
Require EckmannHilton.
Require Rewriting.

Import EckmannHilton.
Import EH.

Local Notation X0 := (gen EHGen.x).
Local Notation A := (gen EHGen.alpha).
Local Notation B := (gen EHGen.beta).

(** ** §1 The count.
    [wt t] is the number of occurrences of α and β in the cell that [t]
    denotes, when [t] has dimension at least 2, and 0 below dimension 2.
    A source or target keeps the count from dimension 3 up (all cells of
    dimension 3 and higher are built from identities here) and drops it
    to 0 at dimension 2 and below. *)

Definition is_ab (g : EHGen.Generator) : bool :=
  match g with
  | EHGen.x => false
  | _ => true
  end.

Fixpoint wt (t : Term) : nat :=
  match t with
  | gen g => if is_ab g then 1 else 0
  | src e => match dim e with
             | Some d => if 3 <=? d then wt e else 0
             | None => 0
             end
  | tgt e => match dim e with
             | Some d => if 3 <=? d then wt e else 0
             | None => 0
             end
  | id e => wt e
  | comp k a b => if k <? 2 then wt a + wt b else wt b
  end.

(** In a composite along dimension 2 or higher both parts have the same
    count. *)
Fixpoint bal (t : Term) : Prop :=
  match t with
  | gen _ => True
  | src e => bal e
  | tgt e => bal e
  | id e => bal e
  | comp k a b => bal a /\ bal b /\ (2 <= k -> wt a = wt b)
  end.

Lemma dim_comp_inv : forall k a b d,
  dim (comp k a b) = Some d -> dim a = Some d /\ dim b = Some d /\ k < d.
Proof.
  intros k a b d. simpl.
  destruct (dim a) as [da|]; [| discriminate].
  destruct (dim b) as [db|]; [| discriminate].
  destruct (da =? db) eqn:E1; simpl; [| discriminate].
  destruct (k <? da) eqn:E2; [| discriminate].
  intro H. injection H as <-.
  apply Nat.eqb_eq in E1. apply Nat.ltb_lt in E2. subst. auto.
Qed.

Lemma wt_src_hi : forall e d, dim e = Some d -> 3 <= d -> wt (src e) = wt e.
Proof.
  intros e d D H. cbn [wt]. rewrite D.
  apply Nat.leb_le in H. rewrite H. reflexivity.
Qed.

Lemma wt_src_lo : forall e d, dim e = Some d -> d < 3 -> wt (src e) = 0.
Proof.
  intros e d D H. cbn [wt]. rewrite D.
  apply Nat.leb_gt in H. rewrite H. reflexivity.
Qed.

Lemma wt_tgt_hi : forall e d, dim e = Some d -> 3 <= d -> wt (tgt e) = wt e.
Proof.
  intros e d D H. cbn [wt]. rewrite D.
  apply Nat.leb_le in H. rewrite H. reflexivity.
Qed.

Lemma wt_tgt_lo : forall e d, dim e = Some d -> d < 3 -> wt (tgt e) = 0.
Proof.
  intros e d D H. cbn [wt]. rewrite D.
  apply Nat.leb_gt in H. rewrite H. reflexivity.
Qed.

Lemma wt_comp_lo : forall k a b, k < 2 -> wt (comp k a b) = wt a + wt b.
Proof.
  intros k a b H. cbn [wt]. apply Nat.ltb_lt in H. rewrite H. reflexivity.
Qed.

Lemma wt_comp_hi : forall k a b, 2 <= k -> wt (comp k a b) = wt b.
Proof.
  intros k a b H. cbn [wt]. apply Nat.ltb_ge in H. rewrite H. reflexivity.
Qed.

Lemma wt_iter_id : forall j t, wt (iter_id j t) = wt t.
Proof.
  induction j; intro t; simpl; auto.
Qed.

Lemma dim_iter_src : forall j t m,
  dim t = Some (j + m) -> dim (iter_src j t) = Some m.
Proof.
  induction j; intros t m D; simpl in *; [exact D |].
  fold (iter_src j t). rewrite (IHj t (S m)); [reflexivity |].
  rewrite D. f_equal. lia.
Qed.

Lemma dim_iter_tgt : forall j t m,
  dim t = Some (j + m) -> dim (iter_tgt j t) = Some m.
Proof.
  induction j; intros t m D; simpl in *; [exact D |].
  fold (iter_tgt j t). rewrite (IHj t (S m)); [reflexivity |].
  rewrite D. f_equal. lia.
Qed.

Lemma wt_iter_src_hi : forall j t m,
  dim t = Some (j + m) -> 2 <= m -> wt (iter_src j t) = wt t.
Proof.
  induction j; intros t m D H; [reflexivity |].
  change (iter_src (S j) t) with (src (iter_src j t)).
  assert (D' : dim t = Some (j + S m)) by (rewrite D; f_equal; lia).
  rewrite (wt_src_hi _ (S m)); [| apply dim_iter_src; exact D' | lia].
  apply (IHj t (S m)); [exact D' | lia].
Qed.

Lemma wt_iter_tgt_hi : forall j t m,
  dim t = Some (j + m) -> 2 <= m -> wt (iter_tgt j t) = wt t.
Proof.
  induction j; intros t m D H; [reflexivity |].
  change (iter_tgt (S j) t) with (tgt (iter_tgt j t)).
  assert (D' : dim t = Some (j + S m)) by (rewrite D; f_equal; lia).
  rewrite (wt_tgt_hi _ (S m)); [| apply dim_iter_tgt; exact D' | lia].
  apply (IHj t (S m)); [exact D' | lia].
Qed.

Lemma wt_iter_src_lo : forall j t m,
  dim t = Some (S j + m) -> m < 2 -> wt (iter_src (S j) t) = 0.
Proof.
  intros j t m D H.
  change (iter_src (S j) t) with (src (iter_src j t)).
  apply (wt_src_lo _ (S m)); [| lia].
  apply dim_iter_src. rewrite D. f_equal. lia.
Qed.

Lemma wt_iter_tgt_lo : forall j t m,
  dim t = Some (S j + m) -> m < 2 -> wt (iter_tgt (S j) t) = 0.
Proof.
  intros j t m D H.
  change (iter_tgt (S j) t) with (tgt (iter_tgt j t)).
  apply (wt_tgt_lo _ (S m)); [| lia].
  apply dim_iter_tgt. rewrite D. f_equal. lia.
Qed.

(** ** §2 The count is invariant under provable equality. *)

Scheme wf_min := Minimality for wf Sort Prop
  with eq_min := Minimality for eq_cat Sort Prop.
Combined Scheme wf_eq_min from wf_min, eq_min.

Definition Pwf (t : Term) (n : nat) : Prop :=
  dim t = Some n /\ (n < 2 -> wt t = 0) /\ bal t.

Lemma wt_invariant :
  (forall t n, wf t n -> Pwf t n) /\
  (forall s t, s == t -> wt s = wt t).
Proof.
  apply wf_eq_min; unfold Pwf.
  - (* wf_gen0 *)
    intros g Hb. destruct g; try discriminate Hb.
    simpl. repeat split; auto.
  - (* wf_genB *)
    intros g s t n Hb Hd _ _ _ _.
    split; [simpl; f_equal; exact Hd |].
    split; [| exact I].
    intro Hn. destruct g; simpl in *; try discriminate; lia.
  - (* wf_src *)
    intros e n _ [D [_ Bl]].
    split; [simpl; rewrite D; reflexivity |].
    split; [| exact Bl].
    intro Hn. apply (wt_src_lo e (S n)); [exact D | lia].
  - (* wf_tgt *)
    intros e n _ [D [_ Bl]].
    split; [simpl; rewrite D; reflexivity |].
    split; [| exact Bl].
    intro Hn. apply (wt_tgt_lo e (S n)); [exact D | lia].
  - (* wf_id *)
    intros e n _ [D [Z Bl]].
    split; [simpl; rewrite D; reflexivity |].
    split; [| exact Bl].
    intro Hn. simpl. apply Z. lia.
  - (* wf_comp *)
    intros k a b n _ [Da [Za Ba]] _ [Db [Zb Bb]] Hk _ IH.
    split; [apply dim_comp; assumption |].
    split.
    + intro Hn. rewrite wt_comp_lo by lia. rewrite Za, Zb by lia. reflexivity.
    + simpl. repeat split; auto. intro H2.
      assert (Ea : dim a = Some ((n - k) + k)) by (rewrite Da; f_equal; lia).
      assert (Eb : dim b = Some ((n - k) + k)) by (rewrite Db; f_equal; lia).
      rewrite <- (wt_iter_src_hi (n - k) a k Ea H2).
      rewrite <- (wt_iter_tgt_hi (n - k) b k Eb H2).
      exact IH.
  - (* B_src *)
    intros g s t n Hb _ _.
    destruct g; simpl in Hb; try discriminate Hb;
      injection Hb as <- <-; reflexivity.
  - (* B_tgt *)
    intros g s t n Hb _ _.
    destruct g; simpl in Hb; try discriminate Hb;
      injection Hb as <- <-; reflexivity.
  - (* E1 *) reflexivity.
  - (* E2 *) intros; symmetry; assumption.
  - (* E3 *) intros; etransitivity; eassumption.
  - (* E5 *)
    intros a b n _ IH _ [Da _] _ [Db _].
    cbn [wt]. rewrite Da, Db. destruct (3 <=? S n); auto.
  - (* E6 *)
    intros a b n _ IH _ [Da _] _ [Db _].
    cbn [wt]. rewrite Da, Db. destruct (3 <=? S n); auto.
  - (* E7 *)
    intros a b c e n d _ IH1 _ IH2 _ _ _ _.
    cbn [wt]. destruct (n <? 2); congruence.
  - (* E8 *) intros a b _ IH. exact IH.
  - (* IC1 *)
    intros a n _ [D _] Hn.
    destruct n as [|[|n]]; try lia.
    assert (Ds : dim (src a) = Some (S n)) by (simpl; rewrite D; reflexivity).
    assert (Dt : dim (tgt a) = Some (S n)) by (simpl; rewrite D; reflexivity).
    destruct (le_lt_dec 3 (S n)) as [H3|H3].
    + rewrite (wt_src_hi _ _ Ds H3), (wt_src_hi _ _ Dt H3).
      rewrite (wt_src_hi _ _ D), (wt_tgt_hi _ _ D) by lia. reflexivity.
    + rewrite (wt_src_lo _ _ Ds H3), (wt_src_lo _ _ Dt H3). reflexivity.
  - (* IC2 *)
    intros a n _ [D _] Hn.
    destruct n as [|[|n]]; try lia.
    assert (Ds : dim (src a) = Some (S n)) by (simpl; rewrite D; reflexivity).
    assert (Dt : dim (tgt a) = Some (S n)) by (simpl; rewrite D; reflexivity).
    destruct (le_lt_dec 3 (S n)) as [H3|H3].
    + rewrite (wt_tgt_hi _ _ Ds H3), (wt_tgt_hi _ _ Dt H3).
      rewrite (wt_src_hi _ _ D), (wt_tgt_hi _ _ D) by lia. reflexivity.
    + rewrite (wt_tgt_lo _ _ Ds H3), (wt_tgt_lo _ _ Dt H3). reflexivity.
  - (* IC3 *)
    intros a n _ [D [Z _]].
    assert (Di : dim (id a) = Some (S n)) by (simpl; rewrite D; reflexivity).
    destruct (le_lt_dec 3 (S n)) as [H3|H3].
    + rewrite (wt_src_hi _ _ Di H3). reflexivity.
    + rewrite (wt_src_lo _ _ Di H3). symmetry. apply Z. lia.
  - (* IC4 *)
    intros a n _ [D [Z _]].
    assert (Di : dim (id a) = Some (S n)) by (simpl; rewrite D; reflexivity).
    destruct (le_lt_dec 3 (S n)) as [H3|H3].
    + rewrite (wt_tgt_hi _ _ Di H3). reflexivity.
    + rewrite (wt_tgt_lo _ _ Di H3). symmetry. apply Z. lia.
  - (* IC5 *)
    intros a b n _ [D _].
    destruct (dim_comp_inv _ _ _ _ D) as [Db [Da _]].
    destruct (le_lt_dec 3 (S n)) as [H3|H3].
    + rewrite (wt_src_hi _ _ D H3), (wt_src_hi _ _ Da H3).
      apply wt_comp_hi. lia.
    + rewrite (wt_src_lo _ _ D H3), (wt_src_lo _ _ Da H3). reflexivity.
  - (* IC6 *)
    intros a b n _ [D [_ Bl]].
    destruct (dim_comp_inv _ _ _ _ D) as [Db [Da _]].
    destruct (le_lt_dec 3 (S n)) as [H3|H3].
    + rewrite (wt_tgt_hi _ _ D H3), (wt_tgt_hi _ _ Db H3).
      rewrite wt_comp_hi by lia.
      simpl in Bl. destruct Bl as [_ [_ Bl]]. symmetry. apply Bl. lia.
    + rewrite (wt_tgt_lo _ _ D H3), (wt_tgt_lo _ _ Db H3). reflexivity.
  - (* IC7 *)
    intros a b n d _ [D _] Hd.
    destruct (dim_comp_inv _ _ _ _ D) as [Db [Da _]].
    destruct (le_lt_dec 3 d) as [H3|H3].
    + rewrite (wt_src_hi _ _ D H3). cbn [wt].
      rewrite Da, Db. apply Nat.leb_le in H3. rewrite H3. reflexivity.
    + rewrite (wt_src_lo _ _ D H3).
      rewrite wt_comp_lo by lia.
      rewrite (wt_src_lo _ _ Da H3), (wt_src_lo _ _ Db H3). reflexivity.
  - (* IC8 *)
    intros a b n d _ [D _] Hd.
    destruct (dim_comp_inv _ _ _ _ D) as [Db [Da _]].
    destruct (le_lt_dec 3 d) as [H3|H3].
    + rewrite (wt_tgt_hi _ _ D H3). cbn [wt].
      rewrite Da, Db. apply Nat.leb_le in H3. rewrite H3. reflexivity.
    + rewrite (wt_tgt_lo _ _ D H3).
      rewrite wt_comp_lo by lia.
      rewrite (wt_tgt_lo _ _ Da H3), (wt_tgt_lo _ _ Db H3). reflexivity.
  - (* IC9 *)
    intros a b c n d _ _ _ _.
    cbn [wt]. destruct (n <? 2); lia.
  - (* IC10 *)
    intros a b c e m n d _ _ _ _ _.
    cbn [wt]. destruct (m <? 2), (n <? 2); lia.
  - (* IC11 *)
    intros a n d _ [D _] Hd _ _.
    destruct (le_lt_dec 2 n) as [H2|H2].
    + rewrite wt_comp_hi by lia. rewrite wt_iter_id.
      apply (wt_iter_src_hi (d - n) a n); [rewrite D; f_equal; lia | exact H2].
    + rewrite wt_comp_lo by lia. rewrite wt_iter_id.
      destruct (d - n) as [|j] eqn:Ej; [lia |].
      rewrite (wt_iter_src_lo j a n); [lia | rewrite D; f_equal; lia | exact H2].
  - (* IC12 *)
    intros a n d _ [D _] Hd _ _.
    destruct (le_lt_dec 2 n) as [H2|H2].
    + rewrite wt_comp_hi by lia. reflexivity.
    + rewrite wt_comp_lo by lia. rewrite wt_iter_id.
      destruct (d - n) as [|j] eqn:Ej; [lia |].
      rewrite (wt_iter_tgt_lo j a n); [lia | rewrite D; f_equal; lia | exact H2].
  - (* IC13 *)
    intros a b n d _ _ _. reflexivity.
Qed.

Lemma wt_eq : forall s t, s == t -> wt s = wt t.
Proof. exact (proj2 wt_invariant). Qed.

(** ** §3 The swap of α and β. *)

Definition swg (g : EHGen.Generator) : EHGen.Generator :=
  match g with
  | EHGen.x => EHGen.x
  | EHGen.alpha => EHGen.beta
  | EHGen.beta => EHGen.alpha
  end.

Fixpoint sw (t : Term) : Term :=
  match t with
  | gen g => gen (swg g)
  | src e => src (sw e)
  | tgt e => tgt (sw e)
  | id e => id (sw e)
  | comp k a b => comp k (sw a) (sw b)
  end.

Lemma sw_invol : forall t, sw (sw t) = t.
Proof.
  induction t; simpl; try congruence.
  destruct g; reflexivity.
Qed.

(** A term fixed by the swap contains neither α nor β. *)
Lemma sw_fixed_wt : forall t, sw t = t -> wt t = 0.
Proof.
  induction t; cbn [wt sw]; intro H.
  - destruct g; simpl; try reflexivity; discriminate H.
  - injection H as H. rewrite (IHt H).
    destruct (dim t) as [d|]; [destruct (3 <=? d) |]; reflexivity.
  - injection H as H. rewrite (IHt H).
    destruct (dim t) as [d|]; [destruct (3 <=? d) |]; reflexivity.
  - injection H as H. exact (IHt H).
  - injection H as H1 H2. rewrite (IHt1 H1), (IHt2 H2).
    destruct (n <? 2); reflexivity.
Qed.

Theorem no_symmetric_form : forall N, sw N = N -> ~ (comp 0 A B == N).
Proof.
  intros N HN E.
  apply wt_eq in E. rewrite (sw_fixed_wt N HN) in E.
  simpl in E. discriminate E.
Qed.

Lemma wf_ab : wf (comp 0 A B) 2.
Proof. exact (W0_pq X0 wf_x A B loop2_alpha loop2_beta). Qed.

Lemma wf_ba : wf (comp 0 B A) 2.
Proof. exact (W0_pq X0 wf_x B A loop2_beta loop2_alpha). Qed.

Lemma ab_eq_ba : comp 0 A B == comp 0 B A.
Proof. exact eckmann_hilton_horizontal_commutes. Qed.

(** ** §4 No rewriting relation that is unchanged by the swap decides
    equality by normal forms. *)

Section NoGo.

Variable step : Term -> Term -> Prop.

Inductive steps : Term -> Term -> Prop :=
| steps_refl : forall a, steps a a
| steps_cons : forall a b c, step a b -> steps b c -> steps a c.

Definition normal (a : Term) : Prop := forall b, ~ step a b.

(** Unchanged by the swap. *)
Hypothesis step_sw : forall s t, step s t -> step (sw s) (sw t).

(** Sound on 2-cells. *)
Hypothesis step_sound :
  forall s t, wf s 2 -> step s t -> wf t 2 /\ s == t.

(** Every well-formed 2-cell reaches a normal term. *)
Hypothesis nf_exists :
  forall s, wf s 2 -> exists n, steps s n /\ normal n.

(** Provably equal well-formed 2-cells have the same normal terms. *)
Hypothesis nf_complete :
  forall s t n m, wf s 2 -> wf t 2 -> s == t ->
    steps s n -> normal n -> steps t m -> normal m -> n = m.

Lemma steps_sw : forall s t, steps s t -> steps (sw s) (sw t).
Proof.
  induction 1; [apply steps_refl |].
  apply (steps_cons _ (sw b)); [apply step_sw; assumption | assumption].
Qed.

Lemma normal_sw : forall n, normal n -> normal (sw n).
Proof.
  intros n Hn b Hb. apply step_sw in Hb. rewrite sw_invol in Hb.
  exact (Hn _ Hb).
Qed.

Lemma steps_sound : forall s t, wf s 2 -> steps s t -> wf t 2 /\ s == t.
Proof.
  intros s t W H. induction H.
  - split; [exact W | apply E1_refl].
  - destruct (step_sound _ _ W H) as [Wb Eb].
    destruct (IHsteps Wb) as [Wc Ec].
    split; [exact Wc | exact (E3_trans _ _ _ Eb Ec)].
Qed.

Theorem no_uniform_rewriting : False.
Proof.
  destruct (nf_exists _ wf_ab) as [N [HS HN]].
  assert (HS' : steps (comp 0 B A) (sw N)) by exact (steps_sw _ _ HS).
  assert (HN' : normal (sw N)) by exact (normal_sw _ HN).
  assert (E : N = sw N)
    by exact (nf_complete _ _ _ _ wf_ab wf_ba ab_eq_ba HS HN HS' HN').
  destruct (steps_sound _ _ wf_ab HS) as [_ EN].
  exact (no_symmetric_form N (eq_sym E) EN).
Qed.

End NoGo.

(** The same for a normal-form function. *)
Theorem no_equivariant_normalizer :
  forall nf : Term -> Term,
    (forall t, nf (sw t) = sw (nf t)) ->
    (forall t, wf t 2 -> t == nf t) ->
    (forall s t, wf s 2 -> wf t 2 -> s == t -> nf s = nf t) ->
    False.
Proof.
  intros nf Hsw Hsound Hcomplete.
  assert (E : nf (comp 0 A B) = sw (nf (comp 0 A B))).
  { rewrite <- Hsw. simpl. exact (Hcomplete _ _ wf_ab wf_ba ab_eq_ba). }
  exact (no_symmetric_form _ (eq_sym E) (Hsound _ wf_ab)).
Qed.

(** ** §5 The rules (R1)–(R24). *)

Module RW := Rewriting.RewritingF EHGen EHBdy.

Lemma rule_sw : forall s t, RW.rule s t -> RW.rule (sw s) (sw t).
Proof.
  intros s t H. destruct H; simpl; constructor.
Qed.

Lemma paper_step_sw : forall s t, RW.step s t -> RW.step (sw s) (sw t).
Proof.
  induction 1; simpl.
  - apply RW.rw_rule. apply rule_sw. assumption.
  - apply RW.rw_src. assumption.
  - apply RW.rw_tgt. assumption.
  - apply RW.rw_id. assumption.
  - apply RW.rw_l. assumption.
  - apply RW.rw_r. assumption.
Qed.

(** [no_uniform_rewriting] instantiated at the rules. The first premise
    (soundness of [RW.step]) is false for the rules read on raw terms, by
    [paper_step_unsound] below, so this instance says nothing about them
    as written. It applies to a version of the rules restricted so that
    each step is sound. For the rules as written the result is
    [equal_cells_two_normal_forms]. *)
Theorem paper_rules_cannot_decide :
  (forall s t, wf s 2 -> RW.step s t -> wf t 2 /\ s == t) ->
  (forall s, wf s 2 -> exists n, steps RW.step s n /\ normal RW.step n) ->
  (forall s t n m, wf s 2 -> wf t 2 -> s == t ->
     steps RW.step s n -> normal RW.step n ->
     steps RW.step t m -> normal RW.step m -> n = m) ->
  False.
Proof.
  exact (no_uniform_rewriting RW.step paper_step_sw).
Qed.

(** (R11) read on raw terms applies to the 1-cells id x · id x and gives
    id (x · x), which is not well-formed. So one step takes the
    well-formed 2-cell id (id x · id x) to a term that is not well-formed. *)
Example paper_step_unsound :
  wf (id (comp 0 (id X0) (id X0))) 2 /\
  RW.step (id (comp 0 (id X0) (id X0))) (id (id (comp 0 X0 X0))) /\
  ~ wf (id (id (comp 0 X0 X0))) 2.
Proof.
  split; [| split].
  - apply wf_id. apply wf_comp.
    + apply wf_id. exact wf_x.
    + apply wf_id. exact wf_x.
    + lia.
    + apply (E3_trans _ X0).
      * exact (IC3 X0 0 wf_x).
      * apply E2_sym. exact (IC4 X0 0 wf_x).
  - apply RW.rw_id. apply RW.rw_rule. apply RW.R11.
  - intro W. inversion W; subst.
    match goal with H : wf (id _) 1 |- _ => inversion H; subst end.
    match goal with H : wf (comp 0 _ _) 0 |- _ => inversion H; subst end.
    lia.
Qed.

(** Directly: no rule applies to α · β or to β · α. *)
Ltac no_step :=
  repeat match goal with
  | S : RW.step _ _ |- _ => inversion S; subst; clear S
  | R : RW.rule _ _ |- _ => inversion R; subst; clear R
  end.

Lemma ab_normal : RW.normal (comp 0 A B).
Proof. intros b S. no_step. Qed.

Lemma ba_normal : RW.normal (comp 0 B A).
Proof. intros b S. no_step. Qed.

Theorem equal_cells_two_normal_forms :
  wf (comp 0 A B) 2 /\ wf (comp 0 B A) 2 /\
  comp 0 A B == comp 0 B A /\
  RW.normal (comp 0 A B) /\ RW.normal (comp 0 B A) /\
  comp 0 A B <> comp 0 B A.
Proof.
  repeat split.
  - exact wf_ab.
  - exact wf_ba.
  - exact ab_eq_ba.
  - exact ab_normal.
  - exact ba_normal.
  - intro E. discriminate E.
Qed.

Print Assumptions no_symmetric_form.
Print Assumptions no_uniform_rewriting.
Print Assumptions no_equivariant_normalizer.
Print Assumptions paper_rules_cannot_decide.
Print Assumptions equal_cells_two_normal_forms.
Print Assumptions paper_step_unsound.
