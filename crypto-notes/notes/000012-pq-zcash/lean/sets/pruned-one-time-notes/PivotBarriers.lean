import Mathlib
open Finset
namespace BarrierInequalities
/-- Pivot lemma: if the masses sum to more than th(1+d)^r, some index dominates all earlier mass. -/
theorem pivot (p : ℕ → ℝ) (d th : ℝ) (hd : 0 ≤ d) (hth : 0 ≤ th) (r : ℕ)
    (h : th * (1 + d) ^ r < ∑ i ∈ range r, p i) :
    ∃ j < r, d * max (∑ i ∈ range j, p i) th ≤ p j := by
  by_contra hc
  push Not at hc
  have key : ∀ j ≤ r, max (∑ i ∈ range j, p i) th ≤ th * (1 + d) ^ j := by
    intro j
    induction j with
    | zero => intro _; simp [hth]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hc j (by omega)
      have h3 : (∑ i ∈ range j, p i) ≤ max (∑ i ∈ range j, p i) th := le_max_left _ _
      have h4 : th ≤ max (∑ i ∈ range j, p i) th := le_max_right _ _
      have h5 : (1 + d) * max (∑ i ∈ range j, p i) th ≤ (1 + d) * (th * (1 + d) ^ j) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h6 : 0 ≤ d * max (∑ i ∈ range j, p i) th := mul_nonneg hd (le_trans hth h4)
      rw [sum_range_succ, pow_succ]
      apply max_le <;> nlinarith
  have := le_trans (le_max_left _ _) (key r le_rfl)
  linarith
/-- Pivot with D = 4k: the pivot's mass is at least 4kθ and at least 4k times the earlier mass. -/
theorem pivot_exposure (p : ℕ → ℝ) (k th : ℝ) (hk : 0 ≤ k) (hth : 0 ≤ th) (r : ℕ)
    (h : th * (1 + 4 * k) ^ r < ∑ i ∈ range r, p i) :
    ∃ j < r, 4 * k * th ≤ p j ∧ 4 * k * ∑ i ∈ range j, p i ≤ p j := by
  obtain ⟨j, hj, hp⟩ := pivot p (4 * k) th (by positivity) hth r h
  refine ⟨j, hj, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hp
  · exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hp
/-- Two steps of Theorem 6(a): exposures x t with 4k L t ≤ x t and ∑ x ≤ k give loss ∑ L ≤ 1/4;
and if 1/(4T) < θ with 4kθ ≤ x t for all t < T, then ∑ x > k. -/
theorem quarters (T : ℕ) (hT : 0 < T) (x L : ℕ → ℝ) (k θ : ℝ) (hk : 0 < k)
    (hL : ∀ t < T, 4 * k * L t ≤ x t) :
    (∑ t ∈ range T, x t ≤ k → ∑ t ∈ range T, L t ≤ 1 / 4) ∧
    (1 / (4 * (T : ℝ)) < θ → (∀ t < T, 4 * k * θ ≤ x t) → k < ∑ t ∈ range T, x t) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨fun hX => ?_, fun hθ hx => ?_⟩
  · have h1 : 4 * k * ∑ t ∈ range T, L t ≤ ∑ t ∈ range T, x t := by
      rw [mul_sum]; exact sum_le_sum fun t ht => hL t (mem_range.1 ht)
    nlinarith
  · have h2 : ∑ _t ∈ range T, 4 * k * θ ≤ ∑ t ∈ range T, x t :=
      sum_le_sum fun t ht => hx t (mem_range.1 ht)
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    rw [div_lt_iff₀ (by positivity)] at hθ
    nlinarith [mul_lt_mul_of_pos_left hθ hk]
/-- Routing inequality: for nonnegative weights with w r largest, the square of the mass off r is at most the off-diagonal sum (sum w)^2 - sum w^2. -/
theorem route {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) (r : ι) (hr : r ∈ s)
    (h0 : ∀ j ∈ s, 0 ≤ w j) (hm : ∀ j ∈ s, w j ≤ w r) :
    (∑ j ∈ s.erase r, w j) ^ 2 ≤ (∑ j ∈ s, w j) ^ 2 - ∑ j ∈ s, w j ^ 2 := by
  have e1 := add_sum_erase s w hr
  have e2 := add_sum_erase s (fun j => w j ^ 2) hr
  have h1 : ∑ j ∈ s.erase r, w j ^ 2 ≤ w r * ∑ j ∈ s.erase r, w j := by
    rw [mul_sum]; apply sum_le_sum; intro j hj
    have := mem_of_mem_erase hj
    nlinarith [h0 j this, hm j this]
  have h2 : 0 ≤ ∑ j ∈ s.erase r, w j := sum_nonneg fun j hj => h0 j (mem_of_mem_erase hj)
  have h3 := h0 r hr
  rw [← e1, ← e2]; nlinarith [mul_nonneg h3 h2]
#print axioms pivot
#print axioms pivot_exposure
#print axioms quarters
#print axioms route
end BarrierInequalities
