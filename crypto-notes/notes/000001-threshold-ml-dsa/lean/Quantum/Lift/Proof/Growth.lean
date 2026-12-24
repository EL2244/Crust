import Mathlib
/-! # How fast a bounded polynomial can move

A polynomial of degree `D` that is bounded on `[-1, 1]` grows by at most `ρ^D` on the ellipse of parameter `ρ` (Bernstein).
With Schwarz's lemma this bounds its change near an inner point by a multiple of `D`, and near an end by a multiple of `D²`. -/
noncomputable section
namespace Quantum.Growth
open Polynomial Complex Metric Finset

/-- The bound on the ellipse, for a point written as `(v + 1/v)/2` with `v` in the unit disc. -/
theorem ellipse (p : ℂ[X]) (D : ℕ) (hD : p.natDegree ≤ D) (M : ℝ) (h : ∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x : ℂ)‖ ≤ M)
    (v : ℂ) (v0 : v ≠ 0) (v1 : ‖v‖ ≤ 1) : ‖v‖ ^ D * ‖p.eval ((v + v⁻¹) / 2)‖ ≤ M := by
  let G (v : ℂ) : ℂ := ∑ i ∈ range (D + 1), p.coeff i * (v ^ (D - i) * ((v ^ 2 + 1) / 2) ^ i)
  have eq (v : ℂ) (v0 : v ≠ 0) : G v = v ^ D * p.eval ((v + v⁻¹) / 2) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD), mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hi))
    have : (v ^ 2 + 1) / 2 = v * ((v + v⁻¹) / 2) := by field_simp
    rw [this, Nat.add_sub_cancel_left, mul_pow, pow_add]; ring
  have diff : Differentiable ℂ G := by unfold G; fun_prop
  have := norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball diff.diffContOnCl (C := M) (z := v)
    (fun z hz => by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
      have z0 : z ≠ 0 := fun e => by simp [e] at hz
      have re : (z + z⁻¹) / 2 = (z.re : ℂ) := by
        rw [inv_eq_conj hz, add_conj]; push_cast; ring
      rw [eq z z0, norm_mul, norm_pow, hz, one_pow, one_mul, re]
      exact h _ ((abs_re_le_norm z).trans hz.le))
    (by rw [closure_ball _ one_ne_zero]; simpa using v1)
  rwa [eq v v0, norm_mul, norm_pow] at this
theorem growth (p : ℂ[X]) (D : ℕ) (hD : p.natDegree ≤ D) (M : ℝ) (h : ∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x : ℂ)‖ ≤ M)
    (z : ℂ) (x : ℝ) (x0 : 0 ≤ x) (hz : ‖z - 1‖ + ‖z + 1‖ ≤ 2 + x ^ 2) : ‖p.eval z‖ ≤ M * Real.exp (D * x) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (h 0 (by simp))
  obtain ⟨v, v0, v1, rfl⟩ : ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ ≤ 1 ∧ z = (v + v⁻¹) / 2 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 1) two_pos
    have one : (z + s) * (z - s) = 1 := by linear_combination -hs
    have a0 : z + s ≠ 0 := left_ne_zero_of_mul_eq_one one
    have inv : (z + s)⁻¹ = z - s := inv_eq_of_mul_eq_one_right one
    by_cases c : ‖z + s‖ ≤ 1
    · exact ⟨z + s, a0, c, by rw [inv]; ring⟩
    · refine ⟨(z + s)⁻¹, inv_ne_zero a0, ?_, by rw [inv_inv, inv]; ring⟩
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 c).le
  have r0 : 0 < ‖v‖ := norm_pos_iff.2 v0
  have sum : ‖(v + v⁻¹) / 2 - 1‖ + ‖(v + v⁻¹) / 2 + 1‖ = ‖v‖ + ‖v‖⁻¹ := by
    have a : (v + v⁻¹) / 2 - 1 = (v - 1) ^ 2 / (2 * v) := by field_simp; ring
    have b : (v + v⁻¹) / 2 + 1 = (v + 1) ^ 2 / (2 * v) := by field_simp; ring
    have par := parallelogram_law_with_norm ℝ v 1
    simp only [a, b, norm_div, norm_pow, norm_mul, norm_one, Complex.norm_ofNat] at par ⊢
    field_simp
    nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖v‖⁻¹ := ⟨_, rfl⟩
  have ρ1 : 1 ≤ ρ := hρ ▸ (one_le_inv₀ r0).2 v1
  have one : ‖v‖ * ρ = 1 := hρ ▸ mul_inv_cancel₀ r0.ne'
  have sq : (ρ - 1) ^ 2 ≤ x ^ 2 * ρ := by rw [sum, ← hρ] at hz; nlinarith
  have le : ρ ≤ Real.exp x := by
    have e := Real.sum_le_exp_of_nonneg x0 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at e
    norm_num at e
    by_contra c
    have big : 1 + x + x ^ 2 / 2 + x ^ 3 / 8 < ρ := by nlinarith [pow_nonneg x0 3]
    obtain ⟨t, ht⟩ : ∃ t, t = ρ - 1 - x ^ 2 / 2 := ⟨_, rfl⟩
    have t1 : x + x ^ 3 / 8 < t := by linarith
    have t2 : t ^ 2 ≤ x ^ 2 + x ^ 4 / 4 := by rw [ht]; nlinarith
    nlinarith [pow_nonneg x0 3, pow_nonneg x0 6, mul_self_le_mul_self (by positivity) t1.le]
  have e := ellipse p D hD M h v v0 v1
  calc _ = ρ ^ D * (‖v‖ ^ D * ‖p.eval ((v + v⁻¹) / 2)‖) := by rw [← mul_assoc, ← mul_pow, mul_comm ρ, one, one_pow, one_mul]
    _ ≤ Real.exp x ^ D * M := by gcongr
    _ = _ := by rw [mul_comm, ← Real.exp_nat_mul]
/-- The change from a point `c` of `[-1, 1]`, where the disc of radius `r` around `c` lies in the ellipse for `x = 1/D`. -/
theorem change (p : ℝ[X]) (D : ℕ) (hD : p.natDegree ≤ D) (D1 : 1 ≤ D) (h : ∀ t : ℝ, |t| ≤ 1 → p.eval t ∈ Set.Icc (0 : ℝ) 1)
    (c r : ℝ) (hc : |c| ≤ 1) (hr : ∀ z ∈ ball (c : ℂ) r, ‖z - 1‖ + ‖z + 1‖ ≤ 2 + (1 / D : ℝ) ^ 2) (t : ℝ) (ht : |t - c| < r) :
    |p.eval t - p.eval c| ≤ 2 / r * |t - c| := by
  let P : ℂ[X] := (p - C (1 / 2)).map (algebraMap ℝ ℂ)
  have at' (t : ℝ) : P.eval (t : ℂ) = ((p.eval t - 1 / 2 : ℝ) : ℂ) := by
    have := eval_map_algebraMap (p - C (1 / 2)) (t : ℂ)
    rw [this, show (t : ℂ) = algebraMap ℝ ℂ t from rfl, aeval_algebraMap_apply]
    simp
  have bound (t : ℝ) (ht : |t| ≤ 1) : ‖P.eval (t : ℂ)‖ ≤ 1 / 2 := by
    rw [at', norm_real, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [(h t ht).1], by linarith [(h t ht).2]⟩
  have deg : P.natDegree ≤ D := natDegree_map_le.trans ((natDegree_sub_C).trans_le hD)
  have D0 : (1 : ℝ) ≤ D := by exact_mod_cast D1
  have maps : Set.MapsTo (fun z => P.eval z) (ball (c : ℂ) r) (closedBall (P.eval (c : ℂ)) 2) := fun z hz => by
    have g := growth P D deg _ bound z (1 / D) (by positivity) (hr z hz)
    rw [mul_one_div_cancel (by linarith)] at g
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith [bound c hc, Real.exp_one_lt_d9]
  have := dist_le_div_mul_dist_of_mapsTo_ball P.differentiable.differentiableOn maps (z := (t : ℂ))
    (by rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real]; exact ht)
  rw [dist_eq_norm, dist_eq_norm, at', at', ← ofReal_sub, ← ofReal_sub, norm_real, norm_real] at this
  simpa using this
variable (p : ℝ[X]) (D : ℕ) (hD : p.natDegree ≤ D) (h : ∀ t : ℝ, |t| ≤ 1 → p.eval t ∈ Set.Icc (0 : ℝ) 1)
include hD h
theorem near (c r k : ℝ) (hc : |c| ≤ 1) (r0 : 1 ≤ D → 0 < r) (hk : 1 ≤ D → 2 / r = k) (k0 : 0 ≤ k)
    (hr : ∀ z ∈ ball (c : ℂ) r, ‖z - 1‖ + ‖z + 1‖ ≤ 2 + (1 / D : ℝ) ^ 2) (t : ℝ) (ht : |t| ≤ 1) :
    |p.eval t - p.eval c| ≤ k * |t - c| := by
  rcases Nat.eq_zero_or_pos D with rfl | D1
  · rw [eq_C_of_natDegree_le_zero hD]; simp; positivity
  rw [← hk D1]
  by_cases s : |t - c| < r
  · exact change p D hD D1 h c r hc hr t s
  · have : 2 ≤ 2 / r * |t - c| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (r0 D1)]; linarith [not_lt.1 s]
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) this <;> linarith [(h t ht).1, (h t ht).2, (h c hc).1, (h c hc).2]
/-- Near the middle. -/
theorem middle (t : ℝ) (ht : |t| ≤ 1) : |p.eval t - p.eval 0| ≤ 2 * D * |t| := by
  have := near p D hD h 0 (1 / D) (2 * D) (by simp) (fun D1 => by positivity) (fun D1 => by field_simp) (by positivity)
    (fun z hz => by
      have hz : ‖z‖ < 1 / D := by simpa using hz
      have par := parallelogram_law_with_norm ℝ z 1
      have : ‖z‖ ^ 2 ≤ (1 / D : ℝ) ^ 2 := by gcongr
      rw [norm_one] at par
      refine le_trans (abs_le_of_sq_le_sq' (b := 2 + ‖z‖ ^ 2) ?_ (by positivity)).2 (by linarith)
      nlinarith [sq_nonneg (‖z - 1‖ - ‖z + 1‖), sq_nonneg (‖z‖ ^ 2)]) t ht
  simpa using this
/-- Near the end 1. -/
theorem edge (t : ℝ) (ht : |t| ≤ 1) : |p.eval t - p.eval 1| ≤ 4 * D ^ 2 * |t - 1| :=
  near p D hD h 1 ((1 / D) ^ 2 / 2) (4 * D ^ 2) (by simp) (fun D1 => by positivity) (fun D1 => by field_simp; norm_num)
    (by positivity) (fun z hz => by
      have hz : ‖z - 1‖ < (1 / D : ℝ) ^ 2 / 2 := by simpa [dist_eq_norm] using hz
      have : ‖z + 1‖ ≤ ‖z - 1‖ + 2 := by
        have := norm_add_le (z - 1) 2
        rwa [show z - 1 + 2 = z + 1 by ring, Complex.norm_ofNat] at this
      linarith) t ht
end Quantum.Growth
