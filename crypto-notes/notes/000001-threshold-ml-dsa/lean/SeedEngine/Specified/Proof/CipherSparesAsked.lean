import SeedEngine.Specified.Proof.CipherBase
/-! The blocks that the rule for spare strings asks for. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common

namespace Probe
variable {I V : Type} {t t' : I → V}

theorem asked_andThen (p q : Probe I V) : (p.andThen q).asked t = p.asked t ∪ q.asked t := by
  induction p with
  | stop => simp [andThen, asked]
  | ask i k ih => simp only [andThen, asked, ih, insert_union]

theorem mem_asked_foldr (l : List (Probe I V)) {j : I} : j ∈ (l.foldr andThen stop).asked t ↔ ∃ p ∈ l, j ∈ p.asked t := by
  induction l with
  | nil => simp [asked]
  | cons p l ih => simp [asked_andThen, ih]

/-- The rule asks for the main entries and for those that a list asks for. -/
theorem mem_asked_spares (main : List I) (strings : List (List (I × (V → Prop)))) {j : I} :
    j ∈ (spares main strings).asked t ↔ j ∈ main ∨ ∃ l ∈ strings, j ∈ (untilGood l).asked t := by
  simp only [spares, mem_asked_foldr, List.mem_append, List.mem_map, or_and_right, exists_or]
  refine or_congr ⟨?_, fun h => ⟨_, ⟨j, h, rfl⟩, by simp [asked]⟩⟩ ⟨?_, fun ⟨l, a, b⟩ => ⟨_, ⟨l, a, rfl⟩, b⟩⟩
  · rintro ⟨_, ⟨i, a, rfl⟩, b⟩
    obtain rfl : j = i := by simpa [asked] using b
    exact a
  · rintro ⟨_, ⟨l, a, rfl⟩, b⟩
    exact ⟨l, a, b⟩

theorem asked_untilGood_cons (x : I × (V → Prop)) (l) :
    (untilGood (x :: l)).asked t = insert x.1 (if x.2 (t x.1) then ∅ else (untilGood l).asked t) := by
  rw [untilGood, asked]
  split_ifs <;> rfl

variable {S : Type} {N : ℕ} (place : S → I) (pick : S → V → Fin N) (M : ℕ)

/-- The list of tests for the strings of one value. -/
abbrev tests (l : List S) : List (I × (V → Prop)) := l.map fun s => (place s, fun v => (pick s v).val < M)
/-- The strings in a table. -/
abbrev picked (t : I → V) (l : List S) : List (Fin N) := l.map fun s => pick s (t (place s))

theorem card_asked_tests (l : List S) :
    #((untilGood (tests place pick M l)).asked t) ≤ ((picked place pick t l).takeWhile (M ≤ ·.val)).length + 1 := by
  induction l with
  | nil => simp [untilGood, asked]
  | cons s l ih =>
    rw [tests, List.map_cons, asked_untilGood_cons]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    split_ifs with h
    · simp
    · rw [picked, List.map_cons, List.takeWhile_cons_of_pos (by simpa using h)]
      exact ih

/-- Beside the entry of the first string, the rule asks for one entry for each refusal at most. -/
theorem card_asked_erase (s : S) (l : List S) : #(((untilGood (tests place pick M (s :: l))).asked t).erase (place s)) ≤
    ((picked place pick t (s :: l)).takeWhile (M ≤ ·.val)).length := by
  rw [tests, List.map_cons, asked_untilGood_cons]
  refine (card_le_card (erase_insert_subset _ _)).trans ?_
  split_ifs with h
  · simp
  · rw [picked, List.map_cons, List.takeWhile_cons_of_pos (by simpa using h)]
    exact card_asked_tests place pick M l

theorem picked_agree (l : List S) (h : ∀ j ∈ (untilGood (tests place pick M l)).asked t, t' j = t j) :
    (picked place pick t' l).find? (·.val < M) = (picked place pick t l).find? (·.val < M) ∧
      ((picked place pick t' l).takeWhile (M ≤ ·.val)).length = ((picked place pick t l).takeWhile (M ≤ ·.val)).length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons s l ih =>
    rw [tests, List.map_cons, asked_untilGood_cons] at h
    have e : t' (place s) = t (place s) := h _ (mem_insert_self _ _)
    simp only [picked, List.map_cons, e]
    by_cases g : (pick s (t (place s))).val < M
    · rw [List.find?_cons_of_pos (by simpa using g), List.find?_cons_of_pos (by simpa using g),
        List.takeWhile_cons_of_neg (by simpa using g), List.takeWhile_cons_of_neg (by simpa using g)]
      exact ⟨rfl, rfl⟩
    · have := ih fun j hj => h j (mem_insert_of_mem (by rw [if_neg g]; exact hj))
      rw [List.find?_cons_of_neg (by simpa using g), List.find?_cons_of_neg (by simpa using g),
        List.takeWhile_cons_of_pos (by simpa using g), List.takeWhile_cons_of_pos (by simpa using g), List.length_cons, List.length_cons]
      exact ⟨this.1, congrArg (· + 1) this.2⟩

/-- The entry of a string is asked for if all earlier strings are refused, and only then. -/
theorem mem_asked_tests (l : List S) {j : I} : j ∈ (untilGood (tests place pick M l)).asked t ↔
    ∃ a s b, l = a ++ s :: b ∧ place s = j ∧ ∀ r ∈ a, M ≤ (pick r (t (place r))).val := by
  induction l with
  | nil => simp [untilGood, asked]
  | cons s l ih =>
    rw [tests, List.map_cons, asked_untilGood_cons, mem_insert]
    constructor
    · rintro (rfl | h)
      · exact ⟨[], s, l, rfl, rfl, by simp⟩
      · split_ifs at h with g
        · simp at h
        · obtain ⟨a, r, b, rfl, e, k⟩ := ih.1 h
          exact ⟨s :: a, r, b, rfl, e, by simpa using ⟨by simpa using g, k⟩⟩
    · rintro ⟨_ | ⟨c, a⟩, r, b, e, rfl, k⟩
      · cases e; exact .inl rfl
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        rw [if_neg (by simpa using k s List.mem_cons_self)]
        exact .inr (ih.2 ⟨a, r, b, rfl, rfl, fun x hx => k x (List.mem_cons_of_mem _ hx)⟩)
end Probe

namespace Strung
variable {I Blk ι : Type} [Fintype ι] {b n : ι → ℕ} (w : Strung I Blk ι b n) (M : ι → ℕ) {t t' : I → Blk}

/-- The rule for the strings of one value. -/
abbrev one (i : ι) : Probe I Blk := .untilGood (Probe.tests (w.place i) (w.pick i) (M i) (List.finRange (n i + 1)))

theorem mem_asked {j : I} : j ∈ (w.probe M).asked t ↔ j ∈ w.main ∨ ∃ i, j ∈ (w.one M i).asked t := by
  simp only [probe, Probe.mem_asked_spares, mem_toList, List.mem_map, mem_univ, true_and, List.ofFn_eq_map]
  exact or_congr_right ⟨fun ⟨_, ⟨i, e⟩, h⟩ => ⟨i, by subst e; exact h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩

omit [Fintype ι] in
theorem ofFn_cut (t : I → Blk) (i : ι) :
    List.ofFn ((w.cut t).1 i) = Probe.picked (w.place i) (w.pick i) t (List.finRange (n i + 1)) := by
  rw [List.ofFn_eq_map]
  exact List.map_congr_left fun s _ => w.inside t i s

/-- All main blocks are asked for. -/
theorem main_subset : w.main ⊆ (w.probe M).asked t := fun _ h => (w.mem_asked M).2 (.inl h)

/-- A block is asked for if it is a main block, or holds a string whose earlier strings are all refused, and only then. -/
theorem mem_asked_iff {j : I} : j ∈ (w.probe M).asked t ↔
    j ∈ w.main ∨ ∃ i s, w.place i s = j ∧ ∀ r < s, M i ≤ ((w.cut t).1 i r).val := by
  rw [mem_asked]
  refine or_congr_right (exists_congr fun i => ?_)
  rw [Probe.mem_asked_tests]
  have ord := List.pairwise_lt_finRange (n i + 1)
  constructor
  · rintro ⟨a, s, c, e, p, k⟩
    refine ⟨s, p, fun r hr => w.inside t i r ▸ k r ?_⟩
    have m := List.mem_finRange r
    rw [e] at m ord
    rcases List.mem_append.1 m with m | m
    · exact m
    · rcases List.mem_cons.1 m with rfl | m
      · exact absurd hr (lt_irrefl _)
      · exact absurd hr (not_lt_of_gt (List.rel_of_pairwise_cons (List.pairwise_append.1 ord).2.1 m))
  · rintro ⟨s, p, k⟩
    obtain ⟨a, c, e⟩ := List.append_of_mem (List.mem_finRange s)
    rw [e] at ord
    exact ⟨a, s, c, e, p, fun r hr => w.inside t i r ▸ k r ((List.pairwise_append.1 ord).2.2 r hr s List.mem_cons_self)⟩

/-- The rule asks for the main blocks and for one block more for each refusal at most. -/
theorem card_asked : #((w.probe M).asked t) ≤ #w.main + ∑ i, lead (M i) ((w.cut t).1 i) := by
  have sub : (w.probe M).asked t ⊆ w.main ∪ univ.biUnion fun i => ((w.one M i).asked t).erase (w.place i 0) := fun j hj => by
    by_cases m : j ∈ w.main
    · exact mem_union_left _ m
    · obtain ⟨i, hi⟩ := ((w.mem_asked M).1 hj).resolve_left m
      exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_erase.2 ⟨fun e => m (e ▸ w.first i), hi⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ => ?_)) _))
  rw [lead, ofFn_cut, one, List.finRange_succ]
  exact Probe.card_asked_erase ..

/-- Tables that agree on these blocks give the same first strings that fit, after the same number of refusals. -/
theorem agree (h : ∀ j ∈ (w.probe M).asked t, t' j = t j) (i : ι) :
    (List.ofFn ((w.cut t').1 i)).find? (·.val < M i) = (List.ofFn ((w.cut t).1 i)).find? (·.val < M i) ∧
      lead (M i) ((w.cut t').1 i) = lead (M i) ((w.cut t).1 i) := by
  rw [lead, lead, ofFn_cut, ofFn_cut]
  exact Probe.picked_agree _ _ _ _ fun j hj => h j ((w.mem_asked M).2 (.inr ⟨i, hj⟩))
end Strung

end SeedEngine.Specified
