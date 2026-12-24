import Graupel.Proof.HeadThetaSum
noncomputable section
namespace Graupel.Proof.Head.Theta
open Complex Real

theorem exp_small {y : ℝ} (hy : 47 / 10 ≤ y) : rexp (-y) ≤ 99 / 10000 := by
  have h := Real.sum_le_exp_of_nonneg (x := 47 / 10) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h2 : rexp (47 / 10) ≤ rexp y := Real.exp_le_exp.2 hy
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem norm_zed_le (w : ℝ) : ‖(1 - I * w)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (by simpa using re_le_norm (1 - I * w))

theorem root_zed (w : ℝ) : ∃ q : ℂ, q ^ 2 = (1 - I * w)⁻¹ ∧ 0 < q.re := by
  refine ⟨(1 - I * w)⁻¹ ^ (2⁻¹ : ℂ), cpow_ofNat_inv_pow _ 2, ?_⟩
  have h : 0 < ((1 - I * w)⁻¹).re := by
    rw [inv_re]
    refine div_pos (by simp) (normSq_pos.2 fun h => ?_)
    simpa using congrArg re h
  rw [cpow_inv_two_re]; exact Real.sqrt_pos.2 (by positivity)

theorem node_bound {l w s Y g : ℝ} {q T : ℂ} (hl : 0 < l) (hs : |s| ≤ 5 / 128) (hy : 47 / 10 ≤ Y / (11 / 10 + w ^ 2))
    (hb : Y ≤ π ^ 2 / l * (123 / 128)) (hq : q ^ 2 = (1 - I * w)⁻¹) (hq' : 0 < q.re) (hT : ‖T - 1‖ ≤ 3 / 100)
    (hg : ‖T * T * (1 + (1 - I * w)⁻¹ * s) - 1‖ ≤ g) :
    ∃ m : ℂ, HasSum (fun n : ℤ => ((√(π / l))⁻¹ : ℝ) * cexp (-(l * (1 + s - I * w)) * n ^ 2)) (q * m) ∧
      ‖m - T‖ ≤ 11 / 10 * g + 2061 / 1000 * rexp (-(Y / (11 / 10 + w ^ 2))) := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hre : (1 + s - I * w : ℂ).re = 1 + s := by simp
  have hn : normSq (1 + s - I * w : ℂ) = (1 + s) ^ 2 + w ^ 2 := by simp [normSq_apply, sq]
  have hs0 : 0 < 1 + s := by linarith
  have hpos : 0 < (1 + s) ^ 2 + w ^ 2 := by positivity
  have hY : Y / (11 / 10 + w ^ 2) ≤ π ^ 2 / l * ((1 + s - I * w : ℂ).re / normSq (1 + s - I * w : ℂ)) := by
    rw [hre, hn, ← mul_div_assoc]
    refine div_le_div₀ (by positivity) (hb.trans ?_) hpos (by nlinarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨ρ, θ, h1, h2, h3, h4⟩ := theta hl (c := 1 + s - I * w) (by rw [hre]; linarith) (by linarith) hY
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq'
  have hc0 : (1 - I * w : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have ht : (ρ / q) ^ 2 * (1 + (1 - I * w)⁻¹ * s) = 1 := by
    rw [div_pow, hq]; field_simp; linear_combination h1
  have htre : 0 < (ρ / q).re := by
    refine quotient_re h2 ?_ hq' ?_
    · rw [eq_inv_of_mul_eq_one_left h1, inv_re, hre, hn]; exact div_pos (by linarith) hpos
    · rw [hq, inv_re]; exact div_pos (by simp) (normSq_pos.2 hc0)
  have hv : 123 / 128 ≤ ‖(1 + (1 - I * w)⁻¹ * s : ℂ)‖ := by
    have a : ‖((1 - I * w)⁻¹ * s : ℂ)‖ ≤ 1 * (5 / 128) := by
      rw [norm_mul, norm_real]; exact mul_le_mul (norm_zed_le w) hs (norm_nonneg _) zero_le_one
    have b := norm_sub_norm_le (1 : ℂ) (-((1 - I * w)⁻¹ * s))
    rw [norm_one, norm_neg, sub_neg_eq_add] at b
    linarith
  have hclose := root_close ht htre hT hv hg
  have hsize : ‖ρ / q‖ ≤ 10202 / 10000 := by
    have a := congrArg norm ht
    rw [norm_mul, norm_pow, norm_one] at a
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg ‖ρ / q‖)]
  have hr := exp_small hy
  have hr0 := Real.exp_pos (-(Y / (11 / 10 + w ^ 2)))
  generalize rexp (-(Y / (11 / 10 + w ^ 2))) = r at *
  have hθ : ‖θ - 1‖ ≤ 202 / 100 * r := by
    refine h3.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨ρ / q * θ, by rw [← mul_assoc, mul_div_cancel₀ _ hq0]; exact h4, ?_⟩
  have e : ρ / q * θ - T = (ρ / q - T) + ρ / q * (θ - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hclose ?_)
  rw [norm_mul]
  refine (mul_le_mul hsize hθ (norm_nonneg _) (by norm_num)).trans ?_
  linarith
end Graupel.Proof.Head.Theta
