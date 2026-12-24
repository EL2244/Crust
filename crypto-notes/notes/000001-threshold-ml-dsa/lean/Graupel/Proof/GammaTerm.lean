import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace Graupel.Proof.Gamma
open Real

theorem log_near {κ s : ℝ} (k0 : 0 ≤ κ) (k1 : κ ≤ 2.04) (hs : |s| ≤ 2e-8) : 0 < 1 + κ * (1 - exp (-s)) ∧
    |log (1 + κ * (1 - exp (-s))) - (κ * s - (κ + κ ^ 2) / 2 * s ^ 2)| ≤ 4e-7 * s ^ 2 := by
  have a0 := abs_nonneg s
  have sq : |s| ^ 2 = s ^ 2 := sq_abs s
  have s2 := sq_nonneg s
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - exp (-s) := ⟨_, rfl⟩
  have e1 : |w - (s - s ^ 2 / 2)| ≤ 5e-9 * s ^ 2 := by
    have := Real.exp_bound (x := -s) (by rw [abs_neg]; linarith) (n := 3) (by norm_num)
    rw [abs_neg, abs_sub_comm, show ∑ m ∈ Finset.range 3, (-s) ^ m / m.factorial - exp (-s) = w - (s - s ^ 2 / 2) by
      simp [Finset.sum_range_succ, Nat.factorial, hw]; ring] at this
    refine this.trans ?_
    rw [pow_succ, sq]; norm_num [Nat.factorial]; nlinarith
  have e2 : |w - s| ≤ 0.501 * s ^ 2 := by rw [abs_le] at e1 ⊢; constructor <;> linarith
  have e3 : |w| ≤ 1.001 * |s| := by
    have : |w| ≤ |w - s| + |s| := by simpa using abs_add_le (w - s) s
    nlinarith
  have e4 : |s ^ 2 - w ^ 2| ≤ 2.1e-8 * s ^ 2 := by
    rw [show s ^ 2 - w ^ 2 = -((w - s) * (w + s)) by ring, abs_neg, abs_mul]
    have : |w + s| ≤ 4.01e-8 := (abs_add_le ..).trans (by linarith)
    exact (mul_le_mul e2 this (abs_nonneg _) (by positivity)).trans (by linarith)
  have x1 : |κ * w| ≤ 2.05 * |s| := by
    rw [abs_mul, abs_of_nonneg k0]; exact (mul_le_mul k1 e3 (abs_nonneg _) (by norm_num)).trans (by linarith)
  have x0 := abs_nonneg (κ * w)
  have e5 : |log (1 + κ * w) - (κ * w - (κ * w) ^ 2 / 2)| ≤ 1.8e-7 * s ^ 2 := by
    have := Real.abs_log_sub_add_sum_range_le (x := -(κ * w)) (by rw [abs_neg]; linarith) 2
    rw [abs_neg, show ∑ i ∈ Finset.range 2, (-(κ * w)) ^ (i + 1) / (i + 1) + log (1 - -(κ * w)) =
      log (1 + κ * w) - (κ * w - (κ * w) ^ 2 / 2) by simp [Finset.sum_range_succ]; ring] at this
    refine this.trans ((div_le_iff₀ (by linarith)).2 ?_)
    have p : |κ * w| ^ 2 ≤ 4.21 * s ^ 2 := (pow_le_pow_left₀ x0 x1 2).trans (by rw [mul_pow, sq]; linarith)
    have : |κ * w| ^ (2 + 1) ≤ 4.21 * s ^ 2 * 4.1e-8 := by
      rw [pow_succ]; exact mul_le_mul p (by linarith) x0 (by positivity)
    have : 1.8e-7 * s ^ 2 * 0.999 ≤ 1.8e-7 * s ^ 2 * (1 - |κ * w|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [← hw]
  refine ⟨by linarith [neg_abs_le (κ * w)], ?_⟩
  have y1 : |κ * (w - (s - s ^ 2 / 2))| ≤ 2.04 * (5e-9 * s ^ 2) := by
    rw [abs_mul, abs_of_nonneg k0]; exact mul_le_mul k1 e1 (abs_nonneg _) (by norm_num)
  have y2 : |κ ^ 2 / 2 * (s ^ 2 - w ^ 2)| ≤ 2.09 * (2.1e-8 * s ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul (by nlinarith) e4 (abs_nonneg _) (by norm_num)
  rw [show log (1 + κ * w) - (κ * s - (κ + κ ^ 2) / 2 * s ^ 2) = log (1 + κ * w) - (κ * w - (κ * w) ^ 2 / 2) +
    κ * (w - (s - s ^ 2 / 2)) + κ ^ 2 / 2 * (s ^ 2 - w ^ 2) by ring]
  exact (abs_add_three ..).trans (by linarith)

def Between (f : ℝ → ℝ) (H ε : ℝ) : Prop := ∀ t₀, |t₀| ≤ 43 → 0 ≤ f t₀ ∧ ∃ G h, 0 ≤ h ∧ h ≤ H ∧ ∀ t, |t| ≤ 43 →
  f t₀ * exp (G * (t - t₀) - (h + ε) * (t - t₀) ^ 2) ≤ f t ∧ f t ≤ f t₀ * exp (G * (t - t₀) - (h - ε) * (t - t₀) ^ 2)
variable {f f' : ℝ → ℝ} {H H' ε ε' A b β : ℝ}
theorem Between.congr (h : Between f H ε) (e : ∀ t, |t| ≤ 43 → f' t = f t) : Between f' H ε := fun t₀ h₀ => by
  obtain ⟨p, G, k, k0, k1, hk⟩ := h t₀ h₀
  exact ⟨e t₀ h₀ ▸ p, G, k, k0, k1, fun t ht => by rw [e t ht, e t₀ h₀]; exact hk t ht⟩
theorem Between.mono (h : Between f H ε) (hH : H ≤ H') (hε : ε ≤ ε') : Between f H' ε' := fun t₀ h₀ => by
  obtain ⟨p, G, k, k0, k1, hk⟩ := h t₀ h₀
  refine ⟨p, G, k, k0, k1.trans hH, fun t ht => ?_⟩
  have := mul_le_mul_of_nonneg_right hε (sq_nonneg (t - t₀))
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) p) (hk t ht).1,
    (hk t ht).2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) p)⟩
theorem Between.mul (h : Between f H ε) (h' : Between f' H' ε') : Between (fun t => f t * f' t) (H + H') (ε + ε') :=
  fun t₀ h₀ => by
  obtain ⟨p, G, k, k0, k1, hk⟩ := h t₀ h₀
  obtain ⟨p', G', k', k0', k1', hk'⟩ := h' t₀ h₀
  refine ⟨mul_nonneg p p', G + G', k + k', add_nonneg k0 k0', add_le_add k1 k1', fun t ht => ⟨?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul (hk t ht).1 (hk' t ht).1 (by positivity) (h t ht).1)
    rw [mul_mul_mul_comm, ← exp_add]; congr 2; ring
  · refine (mul_le_mul (hk t ht).2 (hk' t ht).2 (h' t ht).1 (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← exp_add]; congr 2; ring
theorem between_up (hA : 0 ≤ A) : Between (fun t => A * exp (-(b * t))) 0 0 := fun t₀ _ => by
  refine ⟨by positivity, -b, 0, le_rfl, le_rfl, fun t _ => ?_⟩
  have e : exp (-(b * t)) = exp (-(b * t₀)) * exp (-b * (t - t₀) - 0 * (t - t₀) ^ 2) := by rw [← exp_add]; congr 1; ring
  simp only [add_zero, sub_zero, e, mul_assoc, le_refl, and_self]
theorem between_down (hA : 0 ≤ A) (hb : |b| ≤ β) (hβ : 86 * β ≤ 2e-8) (top : ∀ t, |t| ≤ 43 → A * exp (-(b * t)) ≤ 0.67) :
    Between (fun t => 1 - A * exp (-(b * t))) (3.11 * β ^ 2) (4e-7 * β ^ 2) := fun t₀ h₀ => by
  obtain ⟨P, hP⟩ : ∃ P, P = A * exp (-(b * t₀)) := ⟨_, rfl⟩
  have p0 : 0 ≤ P := by rw [hP]; positivity
  have p1 : P ≤ 0.67 := hP ▸ top t₀ h₀
  have q0 : 0 < 1 - P := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = P / (1 - P) := ⟨_, rfl⟩
  have k0 : 0 ≤ κ := by rw [hκ]; positivity
  have k1 : κ ≤ 2.04 := by rw [hκ, div_le_iff₀ q0]; linarith
  have b2 : b ^ 2 ≤ β ^ 2 := sq_abs b ▸ pow_le_pow_left₀ (abs_nonneg b) hb 2
  simp only [← hP]
  refine ⟨q0.le, κ * b, (κ + κ ^ 2) / 2 * b ^ 2, by positivity,
    mul_le_mul (by nlinarith) b2 (sq_nonneg b) (by norm_num), fun t ht => ?_⟩
  have d : |t - t₀| ≤ 86 := (abs_sub ..).trans (by linarith)
  obtain ⟨pos, near⟩ := log_near k0 k1 (s := b * (t - t₀))
    (by rw [abs_mul]; exact (mul_le_mul hb d (abs_nonneg _) ((abs_nonneg b).trans hb)).trans (by linarith))
  have e : 1 - A * exp (-(b * t)) = (1 - P) * exp (log (1 + κ * (1 - exp (-(b * (t - t₀)))))) := by
    rw [exp_log pos, show -(b * t) = -(b * t₀) + -(b * (t - t₀)) by ring, exp_add, ← mul_assoc, ← hP, hκ]; field_simp; ring
  have m := mul_le_mul_of_nonneg_right b2 (sq_nonneg (t - t₀))
  rw [e, abs_le, mul_pow] at *
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [near.1])) q0.le,
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [near.2])) q0.le⟩
end Graupel.Proof.Gamma
