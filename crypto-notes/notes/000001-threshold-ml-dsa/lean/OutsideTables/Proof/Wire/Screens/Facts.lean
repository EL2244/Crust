import OutsideTables.Proof.Wire.Plan

/-! # What the rules of the board give, and the values under a label -/
noncomputable section
namespace OutsideTables.Wire.Screens
open Common SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

/-! ## The invariant -/
/-- All honest signers have sent under the label. -/
def Done (B : Board R) (l : Label R) : Prop := (∃ j, j ∈ B.who l) ∧ l.listing.signers \ Cs ⊆ B.who l
/-- What a later board keeps. -/
structure Next (B B' : Board R) : Prop where
  key : B.key ≠ none → B'.key = B.key
  jobs : ∀ b J, B.jobs b = some J → B'.jobs b = some J
  handed : B.handed ⊆ B'.handed
  who : ∀ l, B.who l ⊆ B'.who l
  sent : ∀ l, ∀ j ∈ B.who l, B'.sent l j = B.sent l j
/-- The attempts of all jobs. -/
def attempts (B : Board R) : Set Name := {a | ∃ J ∈ B.jobs a.unpair.1, a.unpair.2 < J.order.attempts}
structure Jobs (B : Board R) : Prop where
  fine : ∀ b J, B.jobs b = some J → J.Fine C ∧ B.key ≠ none
  count : (attempts B).encard ≤ B.count ∧ B.count ≤ cap
structure Inv (B : Board R) : Prop where
  jobs : Jobs C cap B
  member : ∀ l, ∀ j ∈ B.who l, j ∈ l.listing.signers \ Cs
  listed : ∀ l j, j ∈ B.who (.list l) → ∀ y ∈ l.items, B.Holds C l.signers y
  masked : ∀ l i π j, j ∈ B.who (.mask l i π) → j ∈ B.who (.list l) ∧ i < l.positions.length ∧
    ∀ l' i' π', j ∈ B.who (.mask l' i' π') → (l'.at i').kit = (l.at i).kit → l' = l ∧ i' = i ∧ π' = π
  opened : ∀ l i π v j, j ∈ B.who (.open l i π v) → j ∈ B.who (.mask l i π) ∧ ∀ v', j ∈ B.who (.open l i π v') → v' = v
  answered : ∀ l i π v e j, j ∈ B.who (.answer l i π v e) → j ∈ B.who (.open l i π v) ∧ ∀ l' i' π' v' e', j ∈ B.who (.answer l' i' π' v' e') →
    (l'.at i').attempt = (l.at i).attempt ∨ (l'.at i').kit = (l.at i).kit → (.answer l' i' π' v' e' : Label R) = .answer l i π v e

variable {C Cs cap} {B B' : Board R}
theorem Next.refl (B : Board R) : Next B B := ⟨fun _ => rfl, fun _ _ h => h, le_rfl, fun _ => le_rfl, fun _ _ _ => rfl⟩
theorem Next.holds (n : Next B B') {S y} (h : B.Holds C S y) : B'.Holds C S y := by
  obtain ⟨J, a, b, c, d⟩ := h
  exact ⟨J, n.jobs _ _ a, b, c, fun x hx => n.handed (d x hx)⟩
theorem Next.done (n : Next B B') {l} (h : Done Cs B l) : Done Cs B' l := ⟨h.1.imp fun _ h => n.who _ h, h.2.trans (n.who _)⟩
theorem inv_start : Inv C Cs cap ({} : Board R) where
  jobs := ⟨fun _ _ h => (by cases h), by simp [attempts], Nat.zero_le _⟩
  member _ _ h := absurd h (notMem_empty _)
  listed _ _ h := absurd h (notMem_empty _)
  masked _ _ _ _ h := absurd h (notMem_empty _)
  opened _ _ _ _ _ h := absurd h (notMem_empty _)
  answered _ _ _ _ _ _ h := absurd h (notMem_empty _)
theorem Inv.same (h : Inv C Cs cap B) (n : Next B B') (w : B'.who = B.who) (j : Jobs C cap B') : Inv C Cs cap B' where
  jobs := j
  member := w ▸ h.member
  listed l j hj y hy := n.holds (h.listed l j (w ▸ hj) y hy)
  masked := w ▸ h.masked
  opened := w ▸ h.opened
  answered := w ▸ h.answered
theorem mem_note {j j' : p.Holder} {l l' : Label R} {m} : j' ∈ (B.note j l m).who l' ↔ j' ∈ B.who l' ∨ j' = j ∧ l' = l := by
  by_cases e : l' = l
  · subst e; simp [Board.note, or_comm]
  · simp [Board.note, update_of_ne e, e]
theorem next_note {j : p.Holder} {l : Label R} (hj : j ∉ B.who l) (m) : Next B (B.note j l m) where
  key _ := rfl
  jobs _ _ h := h
  handed := le_rfl
  who _ _ h := mem_note.2 (.inl h)
  sent l' j' h := by
    by_cases e : l' = l
    · subst e
      have : j' ≠ j := fun c => hj (c ▸ h)
      simp [Board.note, update_of_ne this]
    · simp [Board.note, update_of_ne e]
theorem Inv.note (h : Inv C Cs cap B) {j : p.Holder} {l : Label R} (a : B.Allows C Cs cap (.send j l)) (m) : Inv C Cs cap (B.note j l m) := by
  obtain ⟨a, s⟩ := a
  refine ⟨⟨h.jobs.fine, h.jobs.count⟩, fun l' j' hj => ?_, fun l' j' hj => ?_, fun l' i π j' hj => ?_, fun l' i π v j' hj => ?_,
    fun l' i π v e j' hj => ?_⟩
  · rcases mem_note.1 hj with hb | ⟨rfl, rfl⟩
    exacts [h.member _ _ hb, a]
  · rcases mem_note.1 hj with hb | ⟨rfl, rfl⟩
    exacts [h.listed _ _ hb, s.2.2.1]
  · rcases mem_note.1 hj with hb | ⟨rfl, rfl⟩
    · refine ⟨mem_note.2 (.inl (h.masked _ _ _ _ hb).1), (h.masked _ _ _ _ hb).2.1, fun l₂ i₂ π₂ h₂ k => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨rfl, rfl⟩
      exacts [(h.masked _ _ _ _ hb).2.2 _ _ _ h₂ k, absurd hb (s.2.2 _ _ _ k.symm)]
    · refine ⟨mem_note.2 (.inl s.1), s.2.1, fun l₂ i₂ π₂ h₂ k => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨-, e⟩
      · exact absurd h₂ (s.2.2 _ _ _ k)
      · cases e; exact ⟨rfl, rfl, rfl⟩
  · rcases mem_note.1 hj with hb | ⟨rfl, rfl⟩
    · refine ⟨mem_note.2 (.inl (h.opened _ _ _ _ _ hb).1), fun v₂ h₂ => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨rfl, rfl⟩
      exacts [(h.opened _ _ _ _ _ hb).2 _ h₂, absurd hb (s.2 _)]
    · refine ⟨mem_note.2 (.inl s.1), fun v₂ h₂ => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨-, e⟩
      · exact absurd h₂ (s.2 _)
      · cases e; rfl
  · rcases mem_note.1 hj with hb | ⟨rfl, rfl⟩
    · refine ⟨mem_note.2 (.inl (h.answered _ _ _ _ _ _ hb).1), fun l₂ i₂ π₂ v₂ e₂ h₂ k => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨rfl, rfl⟩
      exacts [(h.answered _ _ _ _ _ _ hb).2 _ _ _ _ _ h₂ k, absurd hb (s.2 _ _ _ _ _ (k.imp Eq.symm Eq.symm))]
    · refine ⟨mem_note.2 (.inl s.1), fun l₂ i₂ π₂ v₂ e₂ h₂ k => ?_⟩
      rcases mem_note.1 h₂ with h₂ | ⟨-, e⟩
      exacts [absurd h₂ (s.2 _ _ _ _ _ k), e]
theorem next_job (B : Board R) (b : Name) (J : Job R) : Next B (B.withJob b J) := by
  unfold Board.withJob
  split_ifs with h
  · refine ⟨fun _ => rfl, fun b' J' e => ?_, le_rfl, fun _ => le_rfl, fun _ _ _ => rfl⟩
    have : b' ≠ b := fun c => by rw [c, h] at e; cases e
    simpa [update_of_ne this] using e
  · exact .refl B
theorem Jobs.job (h : Jobs C cap B) {a b J} (al : B.Allows C Cs cap (.hand a b J)) : Jobs C cap (B.withJob b J) := by
  unfold Board.withJob
  split_ifs with e
  swap
  · exact h
  obtain ⟨-, k, -, -, f, c⟩ := al
  have c := (c.resolve_left fun c => by rw [e] at c; cases c).2
  refine ⟨fun b' J' e' => ?_, ?_, c⟩
  · by_cases x : b' = b
    · subst x; cases (update_self ..).symm.trans e'; exact ⟨f, k⟩
    · exact h.fine b' J' ((update_of_ne x ..).symm.trans e')
  · refine (Set.encard_le_encard (t := attempts B ∪ (Nat.pair b) '' (range J.order.attempts : Finset ℕ)) ?_).trans
      ((Set.encard_union_le _ _).trans ?_)
    · rintro n ⟨J', e', i⟩
      by_cases x : n.unpair.1 = b
      · have : J' = J := by
          have e' : update B.jobs b (some J) n.unpair.1 = some J' := e'
          rw [x, update_self] at e'; exact (Option.some.inj e').symm
        exact .inr ⟨n.unpair.2, by simpa [← this] using i, by rw [← x, Nat.pair_unpair]⟩
      · exact .inl ⟨J', (update_of_ne x ..).symm.trans e', i⟩
    · push_cast
      exact add_le_add h.count.1 ((Set.encard_image_le _ _).trans (by rw [← coe_range, Set.encard_coe_eq_coe_finsetCard, card_range]))

/-! ## The items of a position -/
theorem at_items {l : Listing p} {i} (h : i < l.positions.length) : .attempt (l.at i).attempt ∈ l.items ∧ .kit (l.at i).kit ∈ l.items := by
  have : l.at i ∈ l.positions := by rw [Listing.at, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  exact ⟨List.mem_flatMap.2 ⟨_, this, by simp⟩, List.mem_flatMap.2 ⟨_, this, by simp⟩⟩
variable (C) in
/-- Both items of the position are held. -/
def Stands (B : Board R) (l : Listing p) (i : ℕ) : Prop := B.Holds C l.signers (.attempt (l.at i).attempt) ∧ B.Holds C l.signers (.kit (l.at i).kit)
theorem Inv.stands (h : Inv C Cs cap B) {l i π j} (hj : j ∈ B.who (.mask l i π)) : Stands C B l i :=
  have m := h.masked _ _ _ _ hj
  ⟨h.listed _ _ m.1 _ (at_items m.2.1).1, h.listed _ _ m.1 _ (at_items m.2.1).2⟩
theorem holds_set {S S' y} (a : B.Holds C S y) (b : B.Holds C S' y) : S = S' := by
  obtain ⟨J, e, -, rfl, -⟩ := a; obtain ⟨J', e', -, rfl, -⟩ := b
  cases e.symm.trans e'; rfl
/-- A kit has one complete Open. -/
theorem Inv.one_open (h : Inv C Cs cap B) {l i π v j l' i' π' v'} (hj : j ∈ B.who (.mask l i π)) (d : Done Cs B (.open l' i' π' v'))
    (k : (l'.at i').kit = (l.at i).kit) : l' = l ∧ i' = i ∧ π' = π ∧ (j ∈ B.who (.open l i π v) → v' = v) ∧ j ∈ B.who (.open l i π v') := by
  obtain ⟨j', h'⟩ := d.1
  have S : l'.signers = l.signers := holds_set (h.stands (h.opened _ _ _ _ _ h').1).2 (k ▸ (h.stands hj).2)
  have m : j ∈ B.who (.open l' i' π' v') := d.2 (by have := h.member _ _ hj; simp only [Label.listing] at this ⊢; rwa [S])
  obtain ⟨rfl, rfl, rfl⟩ := (h.masked _ _ _ _ hj).2.2 _ _ _ (h.opened _ _ _ _ _ m).1 k
  exact ⟨rfl, rfl, rfl, fun o => (h.opened _ _ _ _ _ o).2 _ m, m⟩
/-- An attempt or a kit has one complete Answer, and each signer of the same item stands in it. -/
theorem Inv.in_answer (h : Inv C Cs cap B) {l i π j l' i' π' v' e'} (hj : j ∈ B.who (.mask l i π)) (d : Done Cs B (.answer l' i' π' v' e'))
    (k : (l'.at i').attempt = (l.at i).attempt ∨ (l'.at i').kit = (l.at i).kit) : j ∈ B.who (.answer l' i' π' v' e') := by
  obtain ⟨j', h'⟩ := d.1
  have s := h.stands (h.opened _ _ _ _ _ (h.answered _ _ _ _ _ _ h').1).1
  have S : l'.signers = l.signers := k.elim (fun k => holds_set s.1 (k ▸ (h.stands hj).1)) fun k => holds_set s.2 (k ▸ (h.stands hj).2)
  exact d.2 (by have := h.member _ _ hj; simp only [Label.listing] at this ⊢; rwa [S])
theorem Inv.done_open (h : Inv C Cs cap B) {l i π v e} (d : Done Cs B (.answer l i π v e)) : Done Cs B (.open l i π v) :=
  ⟨d.1.imp fun _ h' => (h.answered _ _ _ _ _ _ h').1, fun _ hj => (h.answered _ _ _ _ _ _ (d.2 hj)).1⟩
theorem Inv.done_stands (h : Inv C Cs cap B) {l i π v} (d : Done Cs B (.open l i π v)) : Stands C B l i :=
  d.1.elim fun _ h' => h.stands (h.opened _ _ _ _ _ h').1

end OutsideTables.Wire.Screens
