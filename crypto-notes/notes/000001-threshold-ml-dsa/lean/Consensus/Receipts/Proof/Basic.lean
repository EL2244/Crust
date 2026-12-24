import Consensus.Receipts.Statement
/-! # What the entries of one block leave unchanged, and two counts -/
namespace Consensus.Receipts
open Finset
variable {N : ℕ}

/-- The parts of the board that no entry of the running stage changes. -/
structure Same (a b : Board N) : Prop where
  round : b.round = a.round
  start : b.start = a.start
  stage : b.stage = a.stage
  since : b.since = a.since
  closed : b.closed = a.closed
  part : b.now.participants = a.now.participants
  posts : a.stage ≠ .posts → b.now.posts = a.now.posts
  first : a.stage ≠ .heads → b.now.first = a.now.first
  shows : a.stage ≠ .shows → b.now.shows = a.now.shows
  second : a.stage ≠ .bundles → b.now.second = a.now.second

theorem Same.refl (a : Board N) : Same a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Same.put {q : ℕ} {a b : Board N} (h : Same a b) {e : Entry N} (he : b.Admits q e) :
    Same a { b with now := b.now.put e } := by
  cases e with
  | post r s p =>
    have hs : a.stage = .posts := h.stage ▸ he.2.1
    exact ⟨h.round, h.start, h.stage, h.since, h.closed, h.part, fun x => absurd hs x, h.first, h.shows, h.second⟩
  | heads r j H P =>
    have hs : a.stage = .heads := h.stage ▸ he.2.1
    exact ⟨h.round, h.start, h.stage, h.since, h.closed, h.part, h.posts, fun x => absurd hs x, h.shows, h.second⟩
  | shows r s n =>
    have hs : a.stage = .shows := h.stage ▸ he.2.1
    exact ⟨h.round, h.start, h.stage, h.since, h.closed, h.part, h.posts, h.first, fun x => absurd hs x, h.second⟩
  | bundles r j S =>
    have hs : a.stage = .bundles := h.stage ▸ he.2.1
    exact ⟨h.round, h.start, h.stage, h.since, h.closed, h.part, h.posts, h.first, h.shows, fun x => absurd hs x⟩

theorem Same.apply {q : ℕ} {a b : Board N} (h : Same a b) (e : Entry N) : Same a (b.apply q e) := by
  unfold Board.apply
  split
  · exact h.put ‹_›
  · exact h

/-- Induction over the entries of a block. -/
theorem fold_ind {q : ℕ} {P : Board N → Prop} {a : Board N} (l : List (Entry N)) (b : Board N) (hs : Same a b)
    (hb : P b) (step : ∀ b, Same a b → P b → ∀ e ∈ l, b.Admits q e → P { b with now := b.now.put e }) :
    Same a (l.foldl (Board.apply q) b) ∧ P (l.foldl (Board.apply q) b) := by
  induction l generalizing b with
  | nil => exact ⟨hs, hb⟩
  | cons e l ih =>
    refine ih (b.apply q e) (hs.apply e) ?_ fun b hs hb e' he' => step b hs hb e' (List.mem_cons_of_mem _ he')
    unfold Board.apply
    split
    · exact step b hs hb e List.mem_cons_self ‹_›
    · exact hb

theorem card_honest {honest : Finset (Fin N)} (h : #honestᶜ ≤ faults N) : quorum N ≤ #honest := by
  have := card_add_card_compl honest
  simp only [Fintype.card_fin] at this
  unfold quorum
  omega

theorem compl_small {A : Finset (Fin N)} (h : quorum N ≤ #A) : #Aᶜ ≤ faults N := by
  have := card_add_card_compl A
  simp only [Fintype.card_fin] at this
  unfold quorum faults at *
  omega

/-- A quorum holds more than f honest members. -/
theorem quorum_honest {honest A : Finset (Fin N)} (hN : 0 < N) (h : #honestᶜ ≤ faults N) (hA : quorum N ≤ #A) :
    faults N < #(honest ∩ A) := by
  have h1 : #A ≤ #(honest ∩ A) + #honestᶜ := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    by_cases hh : x ∈ honest <;> simp [hx, hh]
  unfold quorum faults at *
  omega

end Consensus.Receipts
