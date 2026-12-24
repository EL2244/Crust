import HelpedWhiteout.Proof.BookInvNew
/-! # The facts hold in each state that the machine reaches -/
noncomputable section
namespace HelpedWhiteout.Book
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {s s' : State n D ι X Y}

/-- A party closes only a batch that it has dealt. -/
def State.ClosesDealt (s : State n D ι X Y) : Prop := ∀ i rid rep, .closed i rid rep ∈ s.log → ∃ b, s.Did i b ∧ b.rid = rid ∧ i ∈ b.S

/-- A process that still has the nonce of a batch belongs to a party that has dealt no batch of that name. -/
theorem Inv.undealt (I : Inv B s) {p : ℕ} {a : Proc n D ι X} (ha : s.procs p = some a) {b : Batch n D ι}
    (nonce : a.nonce = some (b.nonce a.i)) (apart : ∀ j b', s.Did j b' → b'.rid = b.rid → b' = b) {b' : Batch n D ι}
    (hd : s.Did a.i b') : b'.rid ≠ b.rid := fun e => by
  obtain rfl := apart _ _ hd e
  exact (I.nonce p a _ ha nonce).2.1 _ hd rfl

/-- True tags show that their senders have dealt the batch that is held. -/
theorem Inv.tagged (I : Inv B s) {p : ℕ} {a : Proc n D ι X} (ha : s.procs p = some a) {rid : D} {h : Held n D ι X}
    (hh : a.held rid = some h) {j : Fin n} (hj : j = a.i ∨ ∃ b, s.Did j b ∧ b.rid = rid) : s.Did j h.b := by
  obtain ⟨hr, hd, -⟩ := I.held p a rid h ha hh
  rcases hj with rfl | ⟨b, hb, e⟩
  · exact hd
  · obtain rfl := I.apart _ _ _ _ hd hb (e.trans hr.symm)
    exact hb

section Step
variable (I : Inv B s) (st : Step B s s')
include I st

theorem Inv.honest_step : ∀ p a, s'.procs p = some a → a.i ∉ B.C := fun p a' ha' => by
  rcases st.new_proc ha' with h | ⟨a, ha, e⟩
  · exact h
  · exact e ▸ I.honest p a ha

theorem Inv.nonce_step : ∀ p a x, s'.procs p = some a → a.nonce = some x → .hello a.i x ∈ s'.log ∧
    (∀ b, s'.Did a.i b → b.nonce a.i ≠ x) ∧ ∀ p' a', s'.procs p' = some a' → a'.i = a.i → a'.nonce = some x → p' = p := by
  intro p a' x ha' hx
  rcases st.new_nonce ha' hx with ⟨a, ha, hi, hx₀⟩ | ⟨fresh, unlisted, hl, rest⟩
  · obtain ⟨hello, undone, one⟩ := I.nonce p a x ha hx₀
    rw [← hi]
    refine ⟨st.mem hello, fun b ⟨sv, o, hd⟩ e => ?_, fun q c' hc' hci hcx => ?_⟩
    · rcases st.new_dealt hd with hd | ⟨q, c, hc, hci, -, -, hcx, -, -, -, -, -, -, -, spent⟩
      · exact undone b ⟨sv, o, hd⟩ e
      · obtain rfl := one q c hc hci (e ▸ hcx)
        simp [spent a' ha'] at hx
    · rcases st.new_nonce hc' hcx with ⟨c, hc, hci', hcx₀⟩ | ⟨fresh, -⟩
      · exact one q c hc (hci'.trans hci) hcx₀
      · exact (fresh (hci ▸ hello)).elim
  · refine ⟨hl ▸ List.mem_cons_self, fun b ⟨sv, o, hd⟩ => unlisted a'.i b ⟨sv, o, by simpa [hl] using hd⟩, fun q c hc hci hcx => ?_⟩
    by_contra hq
    rw [rest q hq] at hc
    exact fresh (hci ▸ (I.nonce q c x hc hcx).1)

theorem Inv.dealt_step : ∀ i b sv o, .dealt i b sv o ∈ s'.log → i ∉ B.C ∧ i ∈ b.M ∧ B.Shape b.toOrder ∧ B.Room b.toOrder ∧
    .hello i (b.nonce i) ∈ s'.log ∧ sv.head? = some ⟨b.led.U, insert b.triple b.led.O⟩ ∧ b.led.Above (sv.tail.headD .empty) := by
  intro i b sv o hd
  rcases st.new_dealt hd with hd | ⟨p, a, ha, rfl, shape, maker, nonce, above, room, -, rfl, -⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := I.dealt i b sv o hd
    exact ⟨h₁, h₂, h₃, h₄, st.mem h₅, h₆⟩
  · exact ⟨I.honest p a ha, maker, shape, room, st.mem (I.nonce p a _ ha nonce).1, rfl, above⟩

theorem Inv.apart_step : ∀ i b j b', s'.Did i b → s'.Did j b' → b'.rid = b.rid → b' = b := by
  rintro i b j b' ⟨sv, o, hd⟩ ⟨sv', o', hd'⟩ e
  rcases st.new_dealt hd with hd | ⟨p, a, -, -, -, -, -, -, -, apart, -, -, -, hl, -⟩
  · rcases st.new_dealt hd' with hd' | ⟨p, a, -, -, -, -, -, -, -, apart, -⟩
    · exact I.apart i b j b' ⟨sv, o, hd⟩ ⟨sv', o', hd'⟩ e
    · exact (apart i b ⟨sv, o, hd⟩ e.symm).symm
  · rcases List.mem_cons.1 (hl ▸ hd') with hd' | hd'
    · cases hd'; rfl
    · exact apart j b' ⟨sv', o', hd'⟩ e

theorem Inv.once_step : ∀ i b sv o sv' o', .dealt i b sv o ∈ s'.log → .dealt i b sv' o' ∈ s'.log → sv = sv' ∧ o = o' := by
  intro i b sv o sv' o' hd hd'
  rcases st.new_dealt hd with hd | ⟨p, a, ha, rfl, -, -, nonce, -, -, apart, -, -, -, hl, -⟩
  · rcases st.new_dealt hd' with hd' | ⟨p, a, ha, rfl, -, -, nonce, -, -, apart, -⟩
    · exact I.once i b sv o sv' o' hd hd'
    · exact (I.undealt ha nonce apart ⟨sv, o, hd⟩ rfl).elim
  · rcases List.mem_cons.1 (hl ▸ hd') with hd' | hd'
    · cases hd'; exact ⟨rfl, rfl⟩
    · exact (I.undealt ha nonce apart ⟨sv', o', hd'⟩ rfl).elim

theorem Inv.bound_step : ∀ i b msg rq, .bound i b msg rq ∈ s'.log → s'.Did i b ∧ i ∈ b.S ∧ rq.rid = b.rid ∧ rq.k < b.K ∧
    (∀ j ∈ (b.M \ b.S) \ B.C, s'.Did j b) ∧
      ∀ b' msg' rq', .bound i b' msg' rq' ∈ s'.log → rq'.rid = rq.rid → rq'.k = rq.k → rq' = rq := by
  intro i b msg rq hb
  rcases st.new_bound hb with hb | ⟨p, a, h, ha, rfl, hh, rfl, ready, ht, hl, -⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := I.bound i b msg rq hb
    refine ⟨st.did h₁, h₂, h₃, h₄, fun j hj => st.did (h₅ j hj), fun b' msg' rq' hb' e₁ e₂ => ?_⟩
    rcases st.new_bound hb' with hb' | ⟨p, a, h, ha, rfl, hh, rfl, ready, ht, -⟩
    · exact h₆ b' msg' rq' hb' e₁ e₂
    · exact (((I.held p a _ h ha hh).2.2.2.2.2 _ _ ht).2.2.1 rfl b msg rq hb e₁.symm e₂.symm).elim
  · obtain ⟨h₁, h₂, -, h₄, -, h₆⟩ := I.held p a _ h ha hh
    obtain ⟨t₁, t₂, t₃, -⟩ := h₆ _ _ ht
    refine ⟨st.did h₂, t₁, h₁.symm, t₂, fun j hj => st.did (h₄ ready j hj), fun b' msg' rq' hb' e₁ e₂ => ?_⟩
    rcases List.mem_cons.1 (hl ▸ hb') with hb' | hb'
    · cases hb'; rfl
    · exact (t₃ rfl b' msg' rq' hb' e₁ e₂).elim

theorem Inv.sure_step : ∀ i b, .sure i b ∈ s'.log → Dealt B s'.log b := by
  intro i b hs
  rcases st.new_sure hs with hs | ⟨p, a, rid, h, ha, rfl, hh, rfl, tags⟩
  · exact ⟨(I.sure i b hs).1, fun j hj => st.did ((I.sure i b hs).2 j hj)⟩
  · obtain ⟨sv, o, hd⟩ := (I.held p a rid h ha hh).2.1
    refine ⟨⟨a.i, mem_sdiff.2 ⟨(I.dealt _ _ _ _ hd).2.1, I.honest p a ha⟩⟩, fun j hj => st.did (I.tagged ha hh ?_)⟩
    by_cases e : j = a.i
    · exact .inl e
    · exact .inr (tags j (mem_sdiff.2 ⟨mem_erase.2 ⟨e, (mem_sdiff.1 hj).1⟩, (mem_sdiff.1 hj).2⟩))

theorem Inv.closed_step (C : s.ClosesDealt) : s'.ClosesDealt := by
  intro i rid rep hc
  rcases st.new_closed hc with hc | ⟨p, a, h, ha, rfl, hh, signer, -⟩
  · obtain ⟨b, hd, e⟩ := C i rid rep hc
    exact ⟨b, st.did hd, e⟩
  · obtain ⟨h₁, h₂, -⟩ := I.held p a rid h ha hh
    exact ⟨h.b, st.did h₂, h₁, signer⟩

theorem Inv.held_step (C : s.ClosesDealt) : ∀ p a rid h, s'.procs p = some a → a.held rid = some h → h.b.rid = rid ∧ s'.Did a.i h.b ∧
    (∀ p' a', s'.procs p' = some a' → a'.i = a.i → a'.held rid ≠ none → p' = p) ∧
    (h.ready → ∀ j ∈ (h.b.M \ h.b.S) \ B.C, s'.Did j h.b) ∧ (∀ rep, .closed a.i rid rep ∉ s'.log) ∧
    ∀ k t, h.token k = some t → a.i ∈ h.b.S ∧ k < h.b.K ∧
      (t.bound = none → ∀ b msg rq, .bound a.i b msg rq ∈ s'.log → rq.rid = rid → rq.k ≠ k) ∧
      ∀ rq, t.bound = some rq → rq.rid = rid ∧ rq.k = k ∧ t.cm = rq.L a.i ∧ ∃ msg, .bound a.i h.b msg rq ∈ s'.log := by
  intro p a' rid h' ha' hh'
  rcases st.new_held ha' hh' with ⟨a, h, ha, hi, hh, hb, ready, token⟩ | ⟨a, b, cm, sv, o, ha, hi, nonce, rfl, rfl, apart, hl, rest⟩
  · obtain ⟨h₁, h₂, one, h₄, h₅, h₆⟩ := I.held p a rid h ha hh
    rw [← hi, hb]
    refine ⟨h₁, st.did h₂, fun q c' hc' hci hch => ?_, fun hr j hj => st.did ?_, fun rep hc => ?_, fun k t ht => ?_⟩
    · obtain ⟨g', hg'⟩ := Option.ne_none_iff_exists'.1 hch
      rcases st.new_held hc' hg' with ⟨c, g, hc, hci', hg, -⟩ | ⟨c, b, cm, sv, o, hc, hci', nonce, e, -, apart, -⟩
      · exact one q c hc (hci'.trans hci) (by simp [hg])
      · exact (I.undealt hc nonce apart ((hci'.trans hci).symm ▸ h₂) (h₁.trans e.symm)).elim
    · rcases ready hr with hr | ⟨every, tags⟩
      · exact h₄ hr j hj
      · refine I.tagged ha hh ?_
        by_cases e : j = a.i
        · exact .inl e
        · refine .inr (tags j (mem_sdiff.2 ⟨?_, (mem_sdiff.1 hj).2⟩))
          cases every
          · exact (mem_sdiff.1 hj).1
          · exact mem_erase.2 ⟨e, (mem_sdiff.1 (mem_sdiff.1 hj).1).1⟩
    · rcases st.new_closed hc with hc | ⟨q, c, g, hc, hci, hg, -, -, -, gone⟩
      · exact h₅ rep hc
      · obtain rfl := one q c hc hci (by simp [hg])
        simp [gone a' ha'] at hh'
    · rcases token k t ht with ht₀ | ⟨rq, msg, rfl, rfl, ht₀, rfl, hb⟩
      · obtain ⟨t₁, t₂, t₃, t₄⟩ := h₆ k t ht₀
        refine ⟨t₁, t₂, fun free b msg rq hb e₁ e₂ => ?_, fun rq hrq => ?_⟩
        · rcases st.new_bound hb with hb | ⟨q, c, g, hc, hci, hg, -, -, -, -, now⟩
          · exact t₃ free b msg rq hb e₁ e₂
          · subst e₁ e₂
            obtain rfl := one q c hc hci (by simp [hg])
            simp [now a' h' t ha' hh' ht] at free
        · obtain ⟨r₁, r₂, r₃, msg, r₄⟩ := t₄ rq hrq
          exact ⟨r₁, r₂, r₃, msg, st.mem r₄⟩
      · obtain ⟨t₁, t₂, -⟩ := h₆ _ _ ht₀
        refine ⟨t₁, t₂, fun free => (by cases free), fun rq' e => ?_⟩
        cases e
        exact ⟨rfl, rfl, rfl, msg, hb⟩
  · have new : ∀ b', s.Did a.i b' → b'.rid ≠ b.rid := fun b' => I.undealt ha nonce apart
    rw [← hi]
    refine ⟨rfl, ⟨sv, o, hl ▸ List.mem_cons_self⟩, fun q c hc hci hch => ?_, fun hr => (by cases hr), fun rep hc => ?_, fun k t ht => ?_⟩
    · by_contra hq
      rw [rest q hq] at hc
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hch
      obtain ⟨g₁, g₂, -⟩ := I.held q c _ g hc hg
      exact new g.b (hci ▸ g₂) g₁
    · obtain ⟨b', hd, e, -⟩ := C a.i b.rid rep (by simpa [hl] using hc)
      exact new b' hd e
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨⟨t₁, t₂⟩, rfl⟩ := ht
      refine ⟨t₁, t₂, fun _ b' msg rq hb e _ => ?_, fun rq e => by cases e⟩
      obtain ⟨hd, -, e', -⟩ := I.bound a.i b' msg rq (by simpa [hl] using hb)
      exact new b' hd (e'.symm.trans e)

theorem Inv.step (C : s.ClosesDealt) : Inv B s' :=
  ⟨I.honest_step st, I.nonce_step st, I.dealt_step st, I.apart_step st, I.once_step st, I.held_step st C, I.bound_step st,
    I.sure_step st⟩
end Step

theorem Reach.inv (hs : Reach B all s) : Inv B s ∧ s.ClosesDealt := by
  refine hs.steps (P := fun s => Inv B s ∧ s.ClosesDealt) ⟨?_, ?_⟩ fun s s' _ ih st => ⟨ih.1.step st ih.2, ih.1.closed_step st ih.2⟩
  · constructor <;> simp [State.start, State.Did]
  · simp [State.ClosesDealt, State.start]

theorem facts : Facts := fun _ _ _ _ _ _ _ hs => hs.inv.1
theorem knows : Knows all := fun _ _ _ _ _ _ _ _ hs => hs.inv.1.sure
end HelpedWhiteout.Book
