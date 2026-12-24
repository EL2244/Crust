import Rime.Mldsa87.Proof.MarkNodeTies
noncomputable section
namespace Rime.Lemmas.OneRound.Mark.Node
open Classical Finset Polynomial

theorem coeff_le (p : ℂ[X]) {r M : ℝ} (hr : 0 < r) (h : ∀ ζ : ℂ, ‖ζ‖ = r → ‖p.eval ζ‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ ≤ M / r ^ i := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h r (by simp [hr.le]))
  let q := p.comp (C (r : ℂ) * X)
  have h1 : ‖q.coeff i‖ ^ 2 ≤ ∑ k ∈ q.support, ‖q.coeff k‖ ^ 2 := by
    by_cases hi : i ∈ q.support
    · exact single_le_sum (f := fun k => ‖q.coeff k‖ ^ 2) (fun _ _ => sq_nonneg _) hi
    · rw [notMem_support_iff.1 hi, norm_zero, zero_pow two_ne_zero]; positivity
  have h2 : Real.circleAverage (fun θ => ‖q.eval θ‖ ^ 2) 0 1 ≤ M ^ 2 := by
    refine Real.circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable' (by fun_prop)) fun x hx => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have : ‖x‖ = 1 := by simpa using hx
    simp only [q, eval_comp, eval_mul, eval_C, eval_X]
    exact h _ (by simp [this, hr.le])
  have h3 : ‖q.coeff i‖ ≤ M :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1 (h1.trans (q.sum_sq_norm_coeff_eq_circleAverage.trans_le h2))
  rw [le_div_iff₀ (pow_pos hr i)]
  simpa [q, abs_of_pos hr] using h3
theorem eval_moves (p : ℂ[X]) {c : ℝ} (g : ∀ z : ℂ, ‖p.eval z‖ ≤ Real.exp (c * ‖z‖)) (hc : 0 < c) (z h : ℂ)
    (hh : 2 * c * ‖h‖ ≤ 1) : ‖p.eval (z + h) - p.eval z‖ ≤ 6 * c * ‖h‖ * Real.exp (c * ‖z‖) := by
  set M := Real.exp 1 * Real.exp (c * ‖z‖) with hM
  have M0 : 0 ≤ M := by positivity
  have co (k : ℕ) : ‖(taylor z p).coeff k‖ ≤ M / (1 / c) ^ k := by
    refine coeff_le _ (by positivity) (fun ζ hζ => ?_) k
    rw [taylor_eval, hM, ← Real.exp_add]
    refine (g _).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (norm_add_le ζ z) hc.le
    rw [hζ, mul_add, mul_one_div_cancel hc.ne'] at this
    exact this
  have e : p.eval (z + h) - p.eval z = ∑ k ∈ Ico 1 ((taylor z p).natDegree + 1), (taylor z p).coeff k * h ^ k := by
    rw [add_comm z h, ← taylor_eval, eval_eq_sum_range, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
      taylor_coeff_zero]
    simp
  set t := c * ‖h‖ with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 / 2 := by rw [ht]; linarith
  have geo : ∑ k ∈ Ico 1 ((taylor z p).natDegree + 1), t ^ k ≤ 2 * t := by
    refine (geom_sum_Ico_le_of_lt_one t0 (by linarith)).trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    nlinarith
  have each (k : ℕ) : ‖(taylor z p).coeff k * h ^ k‖ ≤ M * t ^ k := by
    rw [norm_mul, norm_pow, ht, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((co k).trans_eq ?_) (by positivity)
    rw [one_div, inv_pow, div_inv_eq_mul]
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => each k).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left geo M0).trans ?_
  have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have := mul_le_mul_of_nonneg_right e3 (show 0 ≤ Real.exp (c * ‖z‖) * (2 * t) by positivity)
  rw [hM, ht] at *
  nlinarith
theorem moves : Moves := fun _ _ v c z h g hc hh => by
  have := eval_moves (poly v) g hc z h (by simpa using hh)
  rw [← Complex.ofReal_add, eval_real, eval_real, ← Complex.ofReal_sub] at this
  simpa only [Complex.norm_real, Real.norm_eq_abs] using this
end Rime.Lemmas.OneRound.Mark.Node
