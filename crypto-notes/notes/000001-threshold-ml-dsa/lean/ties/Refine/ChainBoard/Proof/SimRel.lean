import Refine.ChainBoard.Proof.SimBase

/-! # The invariant between a session and the model's board -/

namespace Refine.ChainBoard.Proof
open Spec Finset Classical
open Consensus.Receipts (Stage Kind faults quorum Round)

variable {R : Rules} {name : Post → ℕ} {label : ℕ × Dig → ℕ} {h₀ : ℕ} {s : Session} {b : Consensus.Receipts.Board R.n}

variable (R name label h₀ s b) in
/-- Shows without its clauses on closed rounds, and what its induction needs besides. -/
structure Rel : Prop where
  rules : s.rules = R
  round : s.round = b.round
  stage : s.stage = b.stage
  since : s.since = h₀ + b.since
  parts : members R s.participants = b.now.participants
  partsIn : s.participants ⊆ Icc 1 R.n
  lists : Lists R name label b.now (if rank s.stage ≤ 1 then b.now.senders else b.now.standing R.t) s.posts
  readers : members R s.readers =
    (match s.stage with | .heads => b.now.readers | .bundles => b.now.lateReaders | _ => ∅)
  readersIn : s.readers ⊆ Icc 1 R.n
  sendersIn : b.now.senders ⊆ b.now.participants
  noFirst : s.stage = .posts → ∀ j, b.now.first j = none
  noShows : rank s.stage ≤ 1 → ∀ j, b.now.shows j = none
  noSecond : rank s.stage ≤ 2 → ∀ j, b.now.second j = none
  showsIn : b.now.shown ⊆ b.now.owing R.t
  parted : ∀ j, ∀ a ∈ s.posts j, BoundStep a.post.step → 0 < R.maxPart a.post.step

section
variable {d : Round R.n} {S : Finset (Fin R.n)} {i : Fin R.n} {a : Place}

theorem members_those (hr : s.rules = R) (hl : Lists R name label d S s.posts) {p : Place → Prop}
    {P : Fin R.n → Prop} [DecidablePred P]
    (h : ∀ i a, s.posts (i.val + 1) = some a → Tells R name label d i a → (p a ↔ P i)) :
    members R (s.those p) = S.filter P := by
  ext i
  obtain ⟨h1, h2⟩ := hl.1 i
  rw [mem_members, mem_those, mem_filter, hr]
  constructor
  · rintro ⟨-, a, ha, pa⟩
    exact ⟨h1.1 (Option.isSome_iff_exists.2 ⟨a, ha⟩), (h i a ha (h2 a ha)).1 pa⟩
  · rintro ⟨hi, hP⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h1.2 hi)
    exact ⟨succ_mem i, a, ha, (h i a ha (h2 a ha)).2 hP⟩

theorem members_senders (hr : s.rules = R) (hl : Lists R name label d S s.posts) : members R s.senders = S := by
  rw [Session.senders, members_those hr hl (P := fun _ => True) fun _ _ _ _ => Iff.rfl, filter_true_of_mem (by simp)]

theorem Tells.heads (h : Tells R name label d i a) : #a.heads = #(d.named i) := by
  rw [← h.2.1, card_members h.2.2.2.2.2.1]
theorem Tells.owed (h : Tells R name label d i a) : #a.owed = #(d.owed i) := by
  rw [← h.2.2.1, card_members h.2.2.2.2.2.2.1]
theorem Tells.bundles (h : Tells R name label d i a) : #a.bundles = #(d.namedBundle i) := by
  rw [← h.2.2.2.2.1, card_members h.2.2.2.2.2.2.2]
theorem Tells.owes (h : Tells R name label d i a) : a.owed = ∅ ↔ d.owed i = ∅ := by
  rw [← card_eq_zero, Tells.owed h, card_eq_zero]
theorem Tells.shown (h : Tells R name label d i a) : a.shown.isSome ↔ i ∈ d.shown := by
  simp [Round.shown, ← h.2.2.2.1]
theorem Tells.bound (h : Tells R name label d i a) : BoundStep a.post.step ↔ i ∈ d.boundSenders := by
  simp only [Round.boundSenders, mem_filter, mem_univ, true_and, h.1, Option.mem_def, Option.some.injEq,
    exists_eq_left', modelPost]
  split
  · simpa
  · split <;> simpa
theorem Tells.parted (h : Tells R name label d i a) (hp : BoundStep a.post.step → 0 < R.maxPart a.post.step) :
    0 < R.maxPart a.post.step ↔ i ∈ d.partedSenders := by
  simp only [Round.partedSenders, mem_filter, mem_univ, true_and, h.1, Option.mem_def, Option.some.injEq,
    exists_eq_left', modelPost]
  split
  · simpa using hp ‹_›
  · split
    · simpa
    · simpa using ‹¬ 0 < _›

theorem boundSenders_subset : d.boundSenders ⊆ d.senders := by
  intro i hi
  simp only [Round.boundSenders, Round.senders, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨p, hp, -⟩ := hi
  exact Option.isSome_iff_exists.2 ⟨p, hp⟩

theorem partedSenders_subset : d.partedSenders ⊆ d.senders := by
  intro i hi
  simp only [Round.partedSenders, Round.senders, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨p, hp, -⟩ := hi
  exact Option.isSome_iff_exists.2 ⟨p, hp⟩

theorem named_empty (h : ∀ j, d.first j = none) : d.named i = ∅ := by simp [Round.named, h]
theorem owed_empty (h : ∀ j, d.first j = none) : d.owed i = ∅ := by simp [Round.owed, h]
theorem readers_empty (h : ∀ j, d.first j = none) : d.readers = ∅ := by simp [Round.readers, h]
theorem shown_empty (h : ∀ j, d.shows j = none) : d.shown = ∅ := by simp [Round.shown, h]
theorem namedBundle_empty (h : ∀ j, d.second j = none) : d.namedBundle i = ∅ := by simp [Round.namedBundle, h]
theorem lateReaders_empty (h : ∀ j, d.second j = none) : d.lateReaders = ∅ := by simp [Round.lateReaders, h]

/-- The places of a subset. -/
theorem lists_among {posts : ℕ → Option Place} (hl : Lists R name label d S posts) {T : Parties}
    (hT : members R T ⊆ S) : Lists R name label d (members R T) (among posts T) := by
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := hl.1 i
    unfold among
    by_cases hi : i.val + 1 ∈ T
    · simp only [hi, if_true, mem_members, iff_true]
      exact ⟨h1.2 (hT (mem_members.2 hi)), h2⟩
    · simp [hi]
  · unfold among
    split
    · exact hl.2 j hj
    · rfl
end

/-- While all senders are listed, the bound senders are the model's. -/
theorem Rel.bound (hf : R.Fits) (h : Rel R name label h₀ s b) (hs : rank s.stage ≤ 1) :
    members R s.bound = if b.now.Bound then b.now.boundSenders else ∅ := by
  have hl := h.lists
  rw [if_pos hs] at hl
  have e : members R (s.those fun a => BoundStep a.post.step) = b.now.boundSenders := by
    rw [members_those h.rules hl (P := (· ∈ b.now.boundSenders)) fun _ _ _ t => Tells.bound t]
    exact (filter_mem_eq_inter).trans (inter_eq_right.2 boundSenders_subset)
  have c : #(s.those fun a => BoundStep a.post.step) = #b.now.boundSenders := by
    rw [← e, card_members (those_subset h.rules _)]
  unfold Session.bound
  rw [c, h.rules, hf.2.1]
  by_cases hb : b.now.Bound
  · rw [if_pos hb, if_pos (show _ < _ from hb), e]
  · rw [if_neg hb, if_neg (show ¬ _ < _ from hb), members_empty]

theorem Rel.partedCard (h : Rel R name label h₀ s b) (hs : rank s.stage ≤ 1) : #s.parted = #b.now.partedSenders := by
  have hl := h.lists
  rw [if_pos hs] at hl
  rw [Session.parted, ← card_members (those_subset h.rules _),
    members_those h.rules hl (P := (· ∈ b.now.partedSenders))
      fun i a ha t => by rw [h.rules]; exact Tells.parted t (h.parted _ a ha),
    filter_mem_eq_inter, inter_eq_right.2 partedSenders_subset]

/-- After heads, the senders that owe and those that have shown are the model's. -/
theorem Rel.owing (h : Rel R name label h₀ s b) (hs : ¬ rank s.stage ≤ 1) : members R s.owing = b.now.owing R.t := by
  have hl := h.lists
  rw [if_neg hs] at hl
  exact members_those h.rules hl fun _ _ _ t => not_congr (Tells.owes t)

theorem Rel.shown (h : Rel R name label h₀ s b) (hs : ¬ rank s.stage ≤ 1) : members R s.shown = b.now.shown := by
  have hl := h.lists
  rw [if_neg hs] at hl
  rw [Session.shown, members_those h.rules hl (P := (· ∈ b.now.shown)) fun _ _ _ t => Tells.shown t, filter_mem_eq_inter]
  exact inter_eq_right.2 (h.showsIn.trans (filter_subset _ _))

/-- A round that has just opened. -/
theorem rel_fresh (hr : s.rules = R) (h1 : s.round = b.round) (h2 : s.stage = .posts) (h3 : b.stage = .posts)
    (h4 : s.since = h₀ + b.since) (h5 : s.participants ⊆ Icc 1 R.n) (h6 : s.posts = fun _ => none)
    (h7 : s.readers = ∅) (h8 : b.now = { participants := members R s.participants }) : Rel R name label h₀ s b where
  rules := hr
  round := h1
  stage := h2.trans h3.symm
  since := h4
  parts := by rw [h8]
  partsIn := h5
  lists := by
    rw [h2, h6, h8]
    exact ⟨fun i => by simp [rank, Round.senders], fun _ _ => rfl⟩
  readers := by rw [h2, h7, members_empty]
  readersIn := by rw [h7]; exact empty_subset _
  sendersIn := by rw [h8]; simp [Round.senders]
  noFirst := by rw [h8]; exact fun _ _ => rfl
  noShows := by rw [h8]; exact fun _ _ => rfl
  noSecond := by rw [h8]; exact fun _ _ => rfl
  showsIn := by rw [h8]; simp [Round.shown]
  parted := by rw [h6]; simp

end Refine.ChainBoard.Proof
