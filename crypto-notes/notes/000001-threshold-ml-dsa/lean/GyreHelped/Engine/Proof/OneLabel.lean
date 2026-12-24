import GyreHelped.Engine.Proof.Joins
import GyreHelped.Proof.Handoff
/-! # One label

What `OneLabel` needs holds in every reached state (`LabelInv`): a batch process's own nonce is its number; the groups of each label
that an honest sender said are spent under its process; an honest sender said at most one label on each group of a batch, since a
label's groups must be unspent; each take met its rules and struck its nonce; and no take is repeated, since a struck nonce stays
struck. Two labels taken on one group of a batch then share an honest sender (`Handoff.overlap`), so they are one. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

/-- What `OneLabel` needs of a reached state. -/
structure LabelInv (s : State p L) : Prop where
  own : ∀ (n : ℕ) (x : Proc p p.κ) (ns : Fin p.M → Nonce p) (a : Fin p.M), s.batches[n]? = some x → x.nonces = some ns →
    x.party = .inl a → (ns a).val = n
  said : ∀ a lab, (a, .label lab) ∈ s.said → ∀ g ∈ lab.req.groups, ((lab.rid.nonces a).val, g) ∈ s.spent
  labelOne : ∀ a lab lab', (a, .label lab) ∈ s.said → (a, .label lab') ∈ s.said → lab.rid = lab'.rid →
    (∃ g ∈ lab.req.groups, g ∈ lab'.req.groups) → lab = lab'
  takes : ∀ i lab nm, (i, lab, nm) ∈ s.takes → lab.req.Rules ∧
    (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧ s.nonces[(lab.req.nonces i).val]? = some (i, false)
  takesNodup : (s.takes.map fun x => (x.1, x.2.1)).Nodup

theorem LabelInv.empty : LabelInv (State.empty : State p L) :=
  ⟨fun _ _ _ _ h => by simp [State.empty] at h, fun _ _ h => by simp [State.empty] at h,
    fun _ _ _ h => by simp [State.empty] at h, fun _ _ _ h => by simp [State.empty] at h, by simp [State.empty]⟩

/-- A change that makes no label and no take, and keeps each batch process's party and nonces. -/
structure Quiet (s s' : State p L) : Prop where
  ext : Extends s s'
  takes : s'.takes = s.takes
  labels : ∀ a lab, (a, .label lab) ∈ s'.said → (a, .label lab) ∈ s.said
  procs : ∀ (n : ℕ) (x' : Proc p p.κ), s'.batches[n]? = some x' → x'.nonces = none ∨
    ∃ x, s.batches[n]? = some x ∧ x'.party = x.party ∧ x'.nonces = x.nonces

theorem Quiet.refl (s : State p L) : Quiet s s :=
  ⟨Extends.refl s, rfl, fun _ _ h => h, fun n x' h => Or.inr ⟨x', h, rfl, rfl⟩⟩

theorem LabelInv.quiet {s s' : State p L} (h : LabelInv s) (q : Quiet s s') : LabelInv s' := by
  refine ⟨fun n x' ns a hx hn hp => ?_, fun a lab hl g hg => ?_, fun a lab lab' h1 h2 => h.labelOne a lab lab'
    (q.labels _ _ h1) (q.labels _ _ h2), fun i lab nm ht => ?_, q.takes ▸ h.takesNodup⟩
  · rcases q.procs n x' hx with e | ⟨x, hx0, e1, e2⟩
    · rw [e] at hn; cases hn
    · exact h.own n x ns a hx0 (e2 ▸ hn) (e1 ▸ hp)
  · exact q.ext.spent.subset (h.said a lab (q.labels _ _ hl) g hg)
  · rw [q.takes] at ht
    obtain ⟨r1, r2, r3⟩ := h.takes i lab nm ht
    exact ⟨r1, fun a ha hc => q.ext.said.subset (r2 a ha hc), q.ext.nonces.2 _ _ r3⟩

/-- A step of a batch process is quiet. -/
theorem quiet_batchStep {s : State p L} {n : ℕ} {x : Proc p p.κ} (hx : s.batches[n]? = some x)
    {y : List (List Fq) × Proc p p.κ × Log p} (hy : StepOk x s.said y) :
    Quiet s { s with batches := s.batches.set n y.2.1, said := y.2.2 } := by
  refine ⟨extends_batchStep hx hy, rfl, fun a lab h => ?_, fun m x' h => Or.inr ?_⟩
  · obtain ⟨-, -, -, l, hl, hn⟩ := hy
    rw [hl] at h
    rcases List.mem_append.1 h with h | h
    · simpa [Said.isLabel] using hn _ h
    · exact h
  · by_cases e : n = m
    · subst e
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at h
      obtain rfl := Option.some.inj h
      exact ⟨x, hx, hy.2.1, hy.2.2.1⟩
    · rw [List.getElem?_set_ne e] at h
      exact ⟨x', h, rfl, rfl⟩
/-- A step of a key generation is quiet. -/
theorem quiet_keyStep {s s₀ : State p L} {n : ℕ} {x : Proc p 1} (hx : s.keys[n]? = some x) (q0 : Quiet s s₀)
    (hk : s₀.keys = s.keys) {y : List (List Fq) × Proc p 1 × Log p} (hy : StepOk x s₀.said y) :
    Quiet s { s₀ with keys := s₀.keys.set n y.2.1, said := y.2.2 } := by
  refine ⟨extends_keyStep hx q0.ext hk hy, q0.takes, fun a lab h => q0.labels _ _ ?_, fun m x' h => q0.procs m x' h⟩
  obtain ⟨-, -, -, l, hl, hn⟩ := hy
  rw [hl] at h
  rcases List.mem_append.1 h with h | h
  · simpa [Said.isLabel] using hn _ h
  · exact h

theorem procStep_quiet (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L) (mv : Move p L)
    (n : PId) (s : State p L) :
    Leaves (fun y => Quiet s y.2) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · rename_i n x hx
      split
      · exact leaves_map _ (leaves_mono (stepPlan_ok _ ⟨fun _ => rfl, by simp⟩ _ _ _ _ _ _ _)
          fun y hy => quiet_batchStep hx hy)
      · exact Quiet.refl s
    · exact Quiet.refl s
  · split
    · rename_i n x hx
      split
      · refine leaves_map _ (leaves_mono (stepPlan_ok _ ⟨fun _ => rfl, fun f hf _ _ => by simp at hf; subst hf; rfl⟩ _ _ _ _ _ _ _)
          fun y hy => quiet_keyStep hx ?_ ?_ hy)
        · split
          · split_ifs
            · exact Quiet.refl s
            · exact ⟨{ Extends.refl s with born := List.prefix_append _ _ }, rfl, fun _ _ h => h,
                fun m x' h => Or.inr ⟨x', h, rfl, rfl⟩⟩
          · split_ifs
            · exact Quiet.refl s
            · refine ⟨extends_said s _, rfl, fun a lab h => ?_, fun m x' h => Or.inr ⟨x', h, rfl, rfl⟩⟩
              rcases List.mem_append.1 h with h | h
              · simp at h
              · exact h
          · exact Quiet.refl s
        · split
          · split_ifs <;> rfl
          · split_ifs <;> rfl
          · rfl
      · split
        · split_ifs with h
          · exact ⟨{ Extends.refl s with keys := grows_set hx ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h,
              by rw [h.1]; exact List.nil_prefix, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
              fun hh => by simp [h.2] at hh⟩ }, rfl, fun _ _ h => h, fun m x' h => Or.inr ⟨x', h, rfl, rfl⟩⟩
          · exact Quiet.refl s
        · exact Quiet.refl s
    · exact Quiet.refl s


/-- A change of other fields than batches, said and takes, which extends, is quiet. -/
theorem quiet_of {s s' : State p L} (e : Extends s s') (hb : s'.batches = s.batches) (hs : s'.said = s.said)
    (ht : s'.takes = s.takes) : Quiet s s' :=
  ⟨e, ht, fun _ _ h => hs ▸ h, fun n x' h => Or.inr ⟨x', hb ▸ h, rfl, rfl⟩⟩

theorem answer_labelInv (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L)
    (mv : Move p L) (s : State p L) (h : LabelInv s) :
    Leaves (fun y => LabelInv y.2) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => h)
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => h)
  | start j r t =>
    simp only [answerWith]; split
    · split_ifs
      · refine h.quiet ⟨{ Extends.refl s with batches := grows_append _ _ }, rfl, fun _ _ h => h, fun m x' hm => ?_⟩
        by_cases hlt : m < s.batches.length
        · rw [List.getElem?_append_left hlt] at hm
          exact Or.inr ⟨x', hm, rfl, rfl⟩
        · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hm
          left
          split_ifs at hm
          obtain rfl := Option.some.inj hm; rfl
      · exact h
    · exact h
  | keygen x r =>
    simp only [answerWith]; split_ifs
    · exact h.quiet (quiet_of { Extends.refl s with keys := grows_append _ _ } rfl rfl rfl)
    · exact h
  | join n ns =>
    simp only [answerWith]; split
    · rename_i x hx
      split_ifs with hj
      · obtain ⟨j, hp, hn⟩ := hj.2
        refine ⟨fun m y ms a hy hym hya => ?_, fun a lab hl g hg => h.said a lab hl g hg, h.labelOne, h.takes, h.takesNodup⟩
        by_cases e : n = m
        · subst e
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hy
          obtain rfl := Option.some.inj hy
          dsimp only at hym hya
          obtain rfl := Option.some.inj hym
          rw [hp] at hya
          obtain rfl := Sum.inl.inj hya
          exact hn
        · rw [List.getElem?_set_ne e] at hy
          exact h.own m y ms a hy hym hya
      · exact h
    · exact h
  | deal n nm => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | take n nm got => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | send n => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | shown n o => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | echo n => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | pass n => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | lists n Ls => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | sealed n Ls => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | toss n => exact leaves_mono (procStep_quiet _ _ _ _ _ _ _) fun y q => h.quiet q
  | handoff n rq named =>
    simp only [answerWith]
    split
    · rename_i x hx
      split
      · rename_i a ns hpa hns
        split
        · rename_i outs key _ _
          split_ifs with hc
          · refine leaves_bind_all _ fun _ => ?_
            have own := h.own n x ns a hx hns hpa
            have hnew : ∀ a' lab', (a', Said.label lab') ∈ (a, Said.label (⟨⟨x.run, x.task, ns⟩, rq, rq.groups.map fun g =>
                ((if h : g < x.task.val then some (outs ⟨g, h⟩) else none).map pubOf).getD fun _ => (true, 0)⟩ : Label p)) ::
                  s.said → (a' = a ∧ lab' = ⟨⟨x.run, x.task, ns⟩, rq, rq.groups.map fun g =>
                ((if h : g < x.task.val then some (outs ⟨g, h⟩) else none).map pubOf).getD fun _ => (true, 0)⟩) ∨
                  (a', Said.label lab') ∈ s.said := by
              intro a' lab' hm
              rcases List.mem_cons.1 hm with e | e
              · simp only [Prod.mk.injEq, Said.label.injEq] at e
                exact Or.inl e
              · exact Or.inr e
            have clash : ∀ lab', (a, Said.label lab') ∈ s.said → lab'.rid = ⟨x.run, x.task, ns⟩ →
                ∀ g ∈ rq.groups, g ∉ lab'.req.groups := by
              intro lab' hl hr g hg hg'
              have := h.said a lab' hl g hg'
              rw [hr] at this
              simp only [own] at this
              exact (hc.2.2 g hg).2 this
            refine ⟨h.own, fun a' lab' hl g hg => ?_, fun a₁ l₁ l₂ h₁ h₂ hr hg => ?_, fun i lab nm ht => ?_, h.takesNodup⟩
            · rcases hnew a' lab' hl with ⟨rfl, rfl⟩ | hl
              · refine List.mem_append_right _ (List.mem_map.2 ⟨g, hg, ?_⟩)
                simp [own]
              · exact List.mem_append_left _ (h.said a' lab' hl g hg)
            · obtain ⟨g, hg1, hg2⟩ := hg
              rcases hnew a₁ l₁ h₁ with ⟨ha, rfl⟩ | o₁ <;> rcases hnew a₁ l₂ h₂ with ⟨ha', rfl⟩ | o₂
              · rfl
              · subst ha; exact absurd hg2 (clash l₂ o₂ hr.symm g hg1)
              · subst ha'; exact absurd hg1 (clash l₁ o₁ hr g hg2)
              · exact h.labelOne a₁ l₁ l₂ o₁ o₂ hr ⟨g, hg1, hg2⟩
            · obtain ⟨r1, r2, r3⟩ := h.takes i lab nm ht
              exact ⟨r1, fun b hb hc' => List.mem_cons_of_mem _ (r2 b hb hc'), r3⟩
          · exact h
        · exact h
      · exact h
    · exact h
  | nonce i =>
    simp only [answerWith]; split_ifs
    · exact h.quiet (quiet_of { Extends.refl s with nonces := ⟨by simp, fun k i' h => by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]⟩ } rfl rfl rfl)
    · exact h
  | accept i lab named =>
    simp only [answerWith]
    split
    · rename_i i' hk
      split_ifs with h1 h2
      · have hk' : s.nonces[(lab.req.nonces i).val]? = some (i, true) := h1.2.1 ▸ hk
        have E := extends_set_nonce hk'
        refine ⟨h.own, h.said, h.labelOne, fun i₀ lab₀ nm₀ ht => ?_, ?_⟩
        · rcases List.mem_append.1 ht with ht | ht
          · obtain ⟨r1, r2, r3⟩ := h.takes i₀ lab₀ nm₀ ht
            exact ⟨r1, r2, E.nonces.2 _ _ r3⟩
          · simp only [List.mem_singleton, Prod.mk.injEq] at ht
            obtain ⟨rfl, rfl, rfl⟩ := ht
            exact ⟨h1.2.2.1, h2.1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk').1⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨h.takesNodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
          rintro rfl
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          subst hb
          obtain ⟨⟨i₀, lab₀, nm₀⟩, hm, e⟩ := List.mem_map.1 ha
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have := (h.takes i₀ lab₀ nm₀ hm).2.2
          rw [hk'] at this
          simp at this
      · exact h.quiet (quiet_of (extends_set_nonce (h1.2.1 ▸ hk)) rfl rfl rfl)
      · exact h
    · exact h
  | receive i r rc =>
    simp only [answerWith]; split_ifs
    · exact h.quiet (quiet_of { Extends.refl s with accepted := List.prefix_append _ _ } rfl rfl rfl)
    · exact h
  | round1 a j msg =>
    simp only [answerWith]
    split
    · split_ifs with hc
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          h.quiet (quiet_of { Extends.refl s with msg1 := update_keeps _ _ hc.2 } rfl rfl rfl)
      · exact h
    · exact h
  | round2 a j e =>
    simp only [answerWith]
    split
    · split_ifs with hc
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          h.quiet (quiet_of { Extends.refl s with e2 := update_keeps _ _ hc } rfl rfl rfl)
      · exact h
    · exact h
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split_ifs with hc
      · have E := h.quiet (quiet_of (s' := { s with v3 := update s.v3 a (update (s.v3 a) j (some (psi, psi'))) })
          { Extends.refl s with v3 := update_keeps _ _ hc } rfl rfl rfl)
        refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => E
        · exact E
      · exact h
    · exact h

/-- Every reached state meets `LabelInv`. -/
theorem Reached.labelInv {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (h : Reached H expandA sl ω s) : LabelInv s := by
  induction h with
  | refl => exact LabelInv.empty
  | tail _ hn ih =>
    obtain ⟨mv, r, hp⟩ := hn
    exact Leaves.of_possible (P := fun y : mv.Reply × State p L => LabelInv y.2)
      (answer_labelInv (Q := Empty) (R := fun _ => Unit) H expandA sl _ ω mv _ ih) hp

/-- Two labels that honest signers took on one group of a batch are one: their senders share an honest helper, which says one
label on each group. -/
theorem LabelInv.oneLabel {s : State p L} (hp : p.Ok) (hb : LabelInv s) :
    (∀ x ∈ s.takes, ∀ y ∈ s.takes, x.2.1.rid = y.2.1.rid → (∃ g ∈ x.2.1.req.groups, g ∈ y.2.1.req.groups) →
      x.2.1 = y.2.1) ∧ (s.takes.map fun x => (x.1, x.2.1)).Nodup := by
  refine ⟨fun x hx y hy hr hg => ?_, hb.takesNodup⟩
  obtain ⟨rx, sx, -⟩ := hb.takes x.1 x.2.1 x.2.2 hx
  obtain ⟨ry, sy, -⟩ := hb.takes y.1 y.2.1 y.2.2 hy
  obtain ⟨a, ha, hc⟩ := Handoff.overlap p.M p.h x.2.1.req.senders y.2.1.req.senders p.Ch hp.2.2.2.2.1 rx.2.2.2.2.2
    ry.2.2.2.2.2
  exact hb.labelOne a _ _ (sx a (Finset.mem_inter.1 ha).1 hc) (sy a (Finset.mem_inter.1 ha).2 hc) hr hg

/-- **One label**. -/
theorem oneLabel : OneLabel := fun _ _ _ _ _ _ _ hp hs => hs.labelInv.oneLabel hp
end GyreHelped.Engine
