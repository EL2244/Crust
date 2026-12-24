import RobustTables.Proof.Sound.PreparePlan
import SeedEngine.Proof.SharingTools

/-! # Progress: the moves of the pass, of Commit and of (A1) -/
noncomputable section
namespace RobustTables.Sound.Batch.Open
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {ε : ℝ} {b : Name} {s t : X.State}

theorem units {V P : Type} [CommRing P] [AddCommGroup V] (π : Points p.Party P) (pr : P →+ V) {a : P} (ha : π.Slot a) {O : Finset p.Party} (hC : C ⊆ C')
    (hO : #C' < #O) : ∑ j ∈ O \ C, pr (π.weight a O j * π.phi a C' (π.x j)) = pr 1 := by
  have e : ∑ j ∈ O, π.weight a O j * π.phi a C' (π.x j) = 1 := by
    have := (Points.shares_fill ha Set.univ C' 1 0).interpolate (P := O) (Set.subset_univ _) hO
    simpa [Points.fill] using this
  rw [← e, map_sum]
  refine sum_subset sdiff_subset fun j hj hn => ?_
  rw [π.phi_mem a (hC (by simpa [hj] using hn)), mul_zero, map_zero]
/-- The units of the honest members of each panel sum to 1. -/
theorem split_sums (fine : X.Fine C C' ε) (m : Named X.R) (a : Name) : (m.split C' a).Sums C a := by
  have hp := fine.ok.profile; have hR := fine.ok.rings; have hf := fine.card
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  exact ⟨fun i => (units X.R.pts₁ X.R.pr₁ (hR.slots _).2.1 fine.sub (by rw [(hp.panels a).1]; omega)).trans hR.linear.2.1,
    fun i => (units X.R.pts₂ X.R.pr₂ (hR.slots _).2.2 fine.sub (by rw [(hp.panels a).2]; omega)).trans hR.linear.2.2.2⟩

theorem step_eq {B : Book p} {k} (h : B.key = some k) (F : Finset p.Party) (x : Call p) : Book.step C F Q x B = B.act C F Q k x := by
  unfold Book.step; rw [h]
theorem plays_pass {j : p.Party} {K : Finset Name} {r} (h : Plays C C' Q key g (play (.pass j b K)) s r t) : t = (s.1.note ∅ (.pass j b K), s.2) :=
  (Prod.mk.inj (mem_fixed_pure.1 (plays_play.1 h))).2
theorem plays_audit {j : p.Party} {a : Name} {r} (ok : s.1.Audits j a ∧ j ∈ members a) (h : Plays C C' Q key g (play (.audit j a)) s r t) :
    t = s ∧ r = some ((s.1.formed j a).1, g.truth C' s.1 s.2.2 a j) := by
  obtain ⟨F, W, V⟩ := s
  have h := plays_play.1 h
  rw [Firm.move, if_pos ok, mem_fixed_map] at h
  obtain ⟨c, hc, e⟩ := h
  rw [mem_truth.1 hc] at e
  exact ⟨(Prod.mk.inj e).2, (Prod.mk.inj e).1⟩

/-- The state after a party has taken an attempt. -/
structure Took (j : p.Party) (a : Name) (s t : X.State) : Prop where
  front : t.1 = s.1
  vault : t.2.2 = s.2.2
  book : t.2.1.desk.book = s.2.1.desk.book.setMarks j (update (s.2.1.desk.book.mark j) (.attempt a) (some .waits))
  sent : t.2.1.desk.committed = s.2.1.desk.committed
  answered : t.2.1.answered = s.2.1.answered
theorem plays_hold {j : p.Party} {a : Name} {r} (ok : s.1.MayHold j (.attempt a)) (k : s.2.1.desk.book.key ≠ none)
    (c : j ∈ p.preparers \ C ∧ .attempt a ∈ s.2.1.desk.book.made ∧ s.2.1.desk.book.mark j (.attempt a) = none)
    (h : Plays C C' Q key g (play (.hold j (.attempt a))) s r t) : Took j a s t := by
  obtain ⟨F, W, V⟩ := s
  have h := plays_play.1 h
  rw [Firm.move, if_pos ok, mem_fixed_map, fixed_whole_lift] at h
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨x, B, V', h1, h2⟩ := (mem_step_call (x := .hold j (.attempt a)) ⟨trivial, trivial⟩).1 hy
  obtain ⟨k', hk⟩ := Option.ne_none_iff_exists'.1 k
  dsimp only at hk c
  rw [step_eq hk] at h1
  dsimp only [Book.act] at h1
  rw [if_pos c] at h1
  obtain ⟨e1, rfl⟩ := path_pure.1 h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  have h2 : y = _ := h2
  subst h2
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The state after a party has sent Commit. -/
structure Commits (j : p.Party) (a : Name) (s t : X.State) : Prop where
  front : t.1 = s.1
  vault : t.2.2 = s.2.2
  book : (a ∈ s.2.1.desk.book.committed ∧ t.2.1.desk.book = s.2.1.desk.book) ∨ a ∉ s.2.1.desk.book.committed ∧
    t.2.1.desk.book = { s.2.1.desk.book with committed := insert a s.2.1.desk.book.committed, tries := s.2.1.desk.book.tries + 1 }
  sent : t.2.1.desk.committed = insert (j, a) s.2.1.desk.committed
  answered : t.2.1.answered = s.2.1.answered
theorem plays_commit (fine : X.Fine C C' ε) {j : p.Party} {a : Name} {r} (ok : s.1.MayHold j (.attempt a) ∧ s.2.1.desk.Waits j a)
    (k : s.2.1.desk.book.key ≠ none) (made : .attempt a ∈ s.2.1.desk.book.made) (cap : a ∉ s.2.1.desk.book.committed → s.2.1.desk.book.tries < Q)
    (h : Plays C C' Q key g (play (.commit j a)) s r t) : Commits j a s t ∧ r = some (if j ∈ members a then some (s.1.formed j a) else none) := by
  obtain ⟨F, W, V⟩ := s
  have h := plays_play.1 h
  rw [Firm.move, if_pos ok, mem_fixed_bind, fixed_whole_lift, fixed_rear_lift] at h
  obtain ⟨⟨⟨x, B⟩, V'⟩, h1, h2⟩ := h
  obtain ⟨k', hk⟩ := Option.ne_none_iff_exists'.1 k
  dsimp only at hk made cap
  rw [mem_booked, step_eq hk] at h1
  dsimp only [Book.act] at h1 h2
  have h2 := mem_fixed_pure.1 h2
  by_cases m : a ∈ W.desk.book.committed
  · rw [if_neg fun c => c.2.1 m] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (path_pure.1 h1).1
    rw [if_pos m] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨⟨rfl, rfl, .inl ⟨m, rfl⟩, rfl, rfl⟩, rfl⟩
  · rw [if_pos ⟨made, m, cap m, split_sums fine _ a⟩] at h1
    obtain ⟨_, -, e⟩ := path_map.1 h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    rw [if_pos (Set.mem_insert _ _)] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨⟨rfl, rfl, .inr ⟨m, rfl⟩, rfl, rfl⟩, rfl⟩

/-- Answers that are all given join to one function. -/
theorem joined_map {β : Type} (d : β) (f : Name → β) (l : List Name) :
    ∃ G, joined d (l.map fun a => (a, some (f a))) = some G ∧ ∀ a ∈ l, G a = f a := by
  refine ⟨_, if_pos (by simp), fun a ha => ?_⟩
  induction l with
  | nil => cases ha
  | cons x l ih =>
    by_cases e : x = a
    · subst e; simp
    · rw [List.map_cons, List.find?_cons_of_neg (by simpa using e)]
      exact ih ((List.mem_cons.1 ha).resolve_left (Ne.symm e))

end RobustTables.Sound.Batch.Open
