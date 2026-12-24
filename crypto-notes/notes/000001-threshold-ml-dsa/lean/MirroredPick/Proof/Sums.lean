import Mathlib
/-! # The count under both signs -/
namespace MirroredPick
open Finset

/-- A function that rises from 0 to 1 inside the zone. -/
structure Rise (c : ℤ) (g : ℤ → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ g d
  le_one : ∀ d, g d ≤ 1
  zero : ∀ d ≤ -c, g d = 0
  one : ∀ d, c ≤ d → g d = 1

theorem sum_le_window {ι : Type} [Fintype ι] {F : ℤ → ℝ} (F0 : ∀ u, 0 ≤ F u) {ψ : ι → ℤ} (hψ : Function.Injective ψ)
    {N : ℕ} {φ : ℕ → ℤ} (hφ : Function.Injective φ) (h : ∀ u, F u ≠ 0 → ∃ t < N, φ t = u) :
    ∑ y, F (ψ y) ≤ ∑ t ∈ range N, F (φ t) := by
  rw [← sum_image (s := univ) (g := ψ) (f := F) hψ.injOn, ← sum_image (s := range N) (g := φ) (f := F) hφ.injOn,
    ← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => F0 u
  obtain ⟨t, ht, e⟩ := h u (mem_filter.1 hu).2
  exact mem_image.2 ⟨t, mem_range.2 ht, e⟩

theorem Rise.telescope {c L : ℕ} {g : ℤ → ℝ} (hg : Rise c g) :
    ∑ t ∈ range (2 * c + L), g (t - c) - ∑ t ∈ range (2 * c + L), g (t - c - L) = L := by
  rw [sum_range_add, add_comm (2 * c) L, sum_range_add]
  have a : ∑ t ∈ range L, g ((2 * c + t : ℕ) - c) = L := by
    rw [sum_congr rfl fun t _ => hg.one _ (by push_cast; omega)]; simp
  have b : ∑ t ∈ range L, g (t - c - L) = 0 :=
    sum_eq_zero fun t ht => hg.zero _ (by have := mem_range.1 ht; omega)
  have e : ∑ t ∈ range (2 * c), g ((L + t : ℕ) - c - L) = ∑ t ∈ range (2 * c), g (t - c) :=
    sum_congr rfl fun t _ => by congr 1; push_cast; ring
  rw [a, b, e]; ring

/-- Two boundaries `S'` and `S' + L` whose zones are apart: over any points and both signs, the chances of lying between
them add up to at most `2L`. -/
theorem mirror_sum {ι : Type} [Fintype ι] {c L : ℕ} {g g' : ℤ → ℝ} (hg : Rise c g) (hg' : Rise c g') (hL : 2 * c ≤ L)
    (S' : ℤ) {ψ ψ' : ι → ℤ} (hψ : Function.Injective ψ) (hψ' : Function.Injective ψ') :
    ∑ y, (g' (ψ y - S') - g (ψ y - (S' + L))) + ∑ y, (g (S' + L - ψ' y) - g' (S' - ψ' y)) ≤ 2 * L := by
  have h1 := sum_le_window (F := fun u => g' (u - S') - g (u - (S' + L))) (N := 2 * c + L) (φ := fun t => S' - c + t)
    (fun u => by
      by_cases h : u - (S' + L) ≤ -c
      · rw [hg.zero _ h, sub_zero]; exact hg'.nonneg _
      · rw [hg'.one _ (by omega), sub_nonneg]; exact hg.le_one _) hψ (fun a b h => by simpa using h)
    (fun u hu => by
      have lo : S' - c < u := by
        by_contra h
        exact hu (by rw [hg.zero _ (by omega), hg'.zero _ (by omega), sub_self])
      have hi : u < S' + L + c := by
        by_contra h
        exact hu (by rw [hg.one _ (by omega), hg'.one _ (by omega), sub_self])
      exact ⟨(u - (S' - c)).toNat, by omega, by omega⟩)
  have h2 := sum_le_window (F := fun u => g (S' + L - u) - g' (S' - u)) (N := 2 * c + L) (φ := fun t => S' + L + c - t)
    (fun u => by
      by_cases h : S' - u ≤ -c
      · rw [hg'.zero _ h, sub_zero]; exact hg.nonneg _
      · rw [hg.one _ (by omega), sub_nonneg]; exact hg'.le_one _) hψ' (fun a b h => by simpa using h)
    (fun u hu => by
      have lo : S' - c < u := by
        by_contra h
        exact hu (by rw [hg.one _ (by omega), hg'.one _ (by omega), sub_self])
      have hi : u < S' + L + c := by
        by_contra h
        exact hu (by rw [hg.zero _ (by omega), hg'.zero _ (by omega), sub_self])
      exact ⟨(S' + L + c - u).toNat, by omega, by omega⟩)
  have e1 : ∑ t ∈ range (2 * c + L), (g' (S' - c + t - S') - g (S' - c + t - (S' + L))) =
      ∑ t ∈ range (2 * c + L), g' (t - c) - ∑ t ∈ range (2 * c + L), g (t - c - L) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by congr 2 <;> ring
  have e2 : ∑ t ∈ range (2 * c + L), (g (S' + L - (S' + L + c - t)) - g' (S' - (S' + L + c - t))) =
      ∑ t ∈ range (2 * c + L), g (t - c) - ∑ t ∈ range (2 * c + L), g' (t - c - L) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by congr 2 <;> ring
  have t1 := hg.telescope (L := L)
  have t2 := hg'.telescope (L := L)
  linarith

/-- The start of the point, as a boundary with a fixed shift. -/
theorem rise_edge {c x : ℤ} (h0 : -c < x) (h1 : x ≤ c) : Rise c fun d => if x ≤ d then 1 else 0 where
  nonneg d := by split_ifs <;> norm_num
  le_one d := by split_ifs <;> norm_num
  zero d h := if_neg (by omega)
  one d h := if_pos (by omega)

end MirroredPick
