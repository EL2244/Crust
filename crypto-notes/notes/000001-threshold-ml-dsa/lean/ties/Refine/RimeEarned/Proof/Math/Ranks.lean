import Refine.RimeEarned.Proof.Math.Pick
/-! # Ranks of candidates -/
noncomputable section
namespace Refine.RimeEarned.Picks
open Classical Finset
/-- The number of entries below k that come before entry a in the order by score, then by number. -/
def rank (s : ℕ → ℕ) (k a : ℕ) : ℕ := ∑ b ∈ range k, if s b < s a ∨ s b = s a ∧ b < a then 1 else 0
variable {s : ℕ → ℕ} {n a b u : ℕ}
theorem rank_card : rank s n a = #{b ∈ range n | s b < s a ∨ s b = s a ∧ b < a} := by rw [card_filter, rank]
theorem rank_mono (ha : a < n) (h : s a < s b ∨ s a = s b ∧ a < b) : rank s n a < rank s n b := by
  rw [rank_card, rank_card]
  refine card_lt_card ⟨fun c hc => ?_, fun hc => ?_⟩
  · rw [mem_filter] at hc ⊢
    exact ⟨hc.1, by have := hc.2; omega⟩
  · have := (mem_filter.1 (hc (mem_filter.2 ⟨mem_range.2 ha, h⟩))).2
    omega
theorem rank_inj (ha : a < n) (hb : b < n) (h : rank s n a = rank s n b) : a = b := by
  by_contra c
  rcases (by omega : (s a < s b ∨ s a = s b ∧ a < b) ∨ (s b < s a ∨ s b = s a ∧ b < a)) with e | e
  · exact (rank_mono ha e).ne h
  · exact (rank_mono hb e).ne' h
theorem rank_lt (ha : a < n) : rank s n a < n := by
  rw [rank_card]
  refine lt_of_lt_of_eq (card_lt_card ⟨filter_subset _ _, fun hc => ?_⟩) (card_range n)
  have := (mem_filter.1 (hc (mem_range.2 ha))).2
  omega
theorem rank_onto (hu : u < n) : ∃ a < n, rank s n a = u := by
  obtain ⟨a, ha, e⟩ := surj_on_of_inj_on_of_card_le (s := range n) (t := range n) (fun a _ => rank s n a)
    (fun a ha => mem_range.2 (rank_lt (mem_range.1 ha))) (fun a b ha hb => rank_inj (mem_range.1 ha) (mem_range.1 hb)) le_rfl u
    (mem_range.2 hu)
  exact ⟨a, mem_range.1 ha, e.symm⟩
theorem count_sum {α : Type} [Inhabited α] (l : List α) (f : α → Bool) : l.countP f = ∑ b ∈ range l.length, if f l[b]! then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.countP_cons, ih]; simp
/-- In a list with rising numbers, the entry with u entries before it is the one of rank u. -/
theorem find_rank {α : Type} [Inhabited α] (l : List (ℕ × α)) (hl : l.Pairwise (·.1 < ·.1)) (score : ℕ × α → ℕ)
    (p : ℕ × α → ℕ × α → Bool) (hp : ∀ y z, p y z ↔ score z < score y ∨ score z = score y ∧ z.1 < y.1) (t : ℕ × α → Bool)
    (ht : ∀ y, t y ↔ l.countP (p y) = u) (hs : ∀ b < l.length, s b = score l[b]!) (ha : a < l.length) (hu : rank s l.length a = u) :
    l.find? t = some l[a]! := by
  have key (c) (hc : c < l.length) : l.countP (p l[c]) = rank s l.length c := by
    rw [count_sum, rank]
    refine sum_congr rfl fun b hb => if_congr ?_ rfl rfl
    have hb := mem_range.1 hb
    rw [hp, hs b hb, hs c hc, getElem!_pos l c hc, getElem!_pos l b hb]
    refine or_congr_right (and_congr_right fun _ => ⟨fun e => ?_, fun e => List.pairwise_iff_getElem.1 hl b c hb hc e⟩)
    by_contra d
    rcases (by omega : b = c ∨ c < b) with rfl | d
    · omega
    · have := List.pairwise_iff_getElem.1 hl c b hc hb d
      omega
  rw [getElem!_pos l a ha, List.find?_eq_some_iff_getElem]
  refine ⟨(ht _).2 ((key a ha).trans hu), a, ha, rfl, fun j hj => ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, ht, key j (by omega), ← hu]
  exact fun e => hj.ne (rank_inj (by omega) ha e)
/-- The first k values that a search over m numbers finds, when it has run to n. -/
theorem take_found {α : Type} (f : ℕ → Option α) {k m : ℕ} (hn : n ≤ m) (hk : ((List.range n).filterMap f).length ≤ k)
    (h : n = m ∨ ((List.range n).filterMap f).length = k) : ((List.range m).filterMap f).take k = (List.range n).filterMap f := by
  rcases h with rfl | h
  · exact List.take_of_length_le hk
  · rw [show m = n + (m - n) by omega, List.range_add, List.filterMap_append, List.take_left' h]
theorem found_rises {α : Type} (f : ℕ → Option α) (n k : ℕ) :
    (((List.range n).filterMap fun i => (f i).map (i, ·)).take k).Pairwise (·.1 < ·.1) := by
  refine List.Pairwise.sublist (List.take_sublist _ _) (List.Pairwise.filterMap _ ?_ List.pairwise_lt_range)
  intro a b h y hy z hz
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact h
end Refine.RimeEarned.Picks
