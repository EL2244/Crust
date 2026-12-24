import Refine.GlazeLevers.Proof.Layout.Text
/-! # The products of a layout keep the caps of a session -/
namespace Refine.GlazeLevers.Products
open Classical Layout
variable {L : Layout}

theorem crossed_lt {y} (h : L.Crossed y) : y.1 < y.2 := by
  obtain ⟨x, -, a, b, ab, -, rfl⟩ := h
  simp only [sample]; omega
theorem rising (f : ℕ) : (((List.range (16 * f)).map within).filter fun y => decide (y.1 < y.2)).length = 6 * f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [show 16 * (f + 1) = 16 * f + 16 by ring, List.range_add, List.map_append, List.filter_append, List.length_append, ih, List.map_map, List.filter_map, List.length_map]
    have : (List.range 16).filter ((fun y : ℕ × ℕ => decide (y.1 < y.2)) ∘ within ∘ fun x => 16 * f + x) = (List.range 16).filter fun x => decide (x / 4 < x % 4) :=
      List.filter_congr fun x hx => by have := List.mem_range.1 hx; exact decide_eq_decide.2 (show (16 * f + x) / 4 < (16 * f + x) / 16 * 4 + (16 * f + x) % 4 ↔ _ by omega)
    rw [this]; rfl
theorem few : 2 * L.products.length ≤ 5 * L.samples := by
  have a : (((List.range (16 * L.fours)).map within).filter L.Crossed).length ≤ 6 * L.fours := by
    rw [← rising]
    exact (List.monotone_filter_right _ fun y h => by simpa using crossed_lt (by simpa using h)).length_le
  have b : 4 * L.fours ≤ L.samples := le_max_right _ _
  simp only [products, List.length_append, List.length_map, List.length_range]; omega
theorem front : L.products.take L.samples = (List.range L.samples).map fun j => (j, j) := List.take_left' (by simp)
theorem back : L.products.drop L.samples = ((List.range (16 * L.fours)).map within).filter L.Crossed := List.drop_left' (by simp)
theorem chain : (L.products.drop L.samples).IsChain fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  rw [back]
  refine List.Pairwise.isChain (List.Pairwise.filter _ (List.pairwise_map.2 (List.pairwise_lt_range.imp fun {a b} h => ?_)))
  simp only [within]; omega
theorem named (h : L.Fits) : ∀ y ∈ L.products.drop L.samples, y.1 < y.2 ∧ y.2 < L.samples := fun y hy =>
  ⟨by rw [back] at hy; exact crossed_lt (by simpa using (List.mem_filter.1 hy).2), ((Lay.apart L h).2.2.2.1 y (List.mem_of_mem_drop hy)).2⟩
theorem last_le : L.last ≤ L.samples := by
  unfold Layout.last
  by_cases h : 0 < L.tail.length
  · have m : L.tail[0]! ∈ L.empty := by rw [getElem!_pos L.tail 0 h]; exact List.mem_of_mem_drop (List.getElem_mem h)
    have := List.mem_range.1 (List.mem_filter.1 m).1
    omega
  · rw [getElem!_neg L.tail 0 h]; simp
theorem some_sample (h : L.Fits) : 0 < L.samples := by
  have a : (L.values + 255) / 256 ≤ L.samples := le_max_left _ _
  have b : 1 ≤ L.values := by have := h.2.1; unfold Layout.values; omega
  omega
end Refine.GlazeLevers.Products
