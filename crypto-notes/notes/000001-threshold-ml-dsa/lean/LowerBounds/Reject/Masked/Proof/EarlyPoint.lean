import LowerBounds.Reject.Masked.Proof.Defs
/-! # A mean square against its part on a set

A function that varies little has nearly the same mean square on a set as on the whole space. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Early
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {Y : Type} [MeasurableSpace Y]

theorem quad (ν : Measure Y) [IsFiniteMeasure ν] {Ψ : Y → ℝ} (h2 : MemLp Ψ 2 ν) (s t : ℝ) :
    Integrable (fun y => Ψ y ^ 2 - s * Ψ y + t) ν ∧
      ∫ y, Ψ y ^ 2 - s * Ψ y + t ∂ν = ∫ y, Ψ y ^ 2 ∂ν - s * ∫ y, Ψ y ∂ν + ν.real Set.univ * t := by
  have h1 : Integrable (fun y => s * Ψ y) ν := (h2.integrable one_le_two).const_mul _
  have hi : Integrable (fun y => Ψ y ^ 2 - s * Ψ y) ν := h2.integrable_sq.sub h1
  refine ⟨hi.add (integrable_const _), ?_⟩
  rw [integral_add hi (integrable_const _), integral_sub h2.integrable_sq h1, integral_const_mul, integral_const,
    smul_eq_mul]

theorem sq_mean_le (ν : Measure Y) [IsFiniteMeasure ν] {Ψ : Y → ℝ} (h2 : MemLp Ψ 2 ν) :
    (∫ y, Ψ y ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ y, Ψ y ^ 2 ∂ν := by
  have key : ∀ t : ℝ, 0 ≤ ν.real Set.univ * (t * t) + -(2 * ∫ y, Ψ y ∂ν) * t + ∫ y, Ψ y ^ 2 ∂ν := fun t => by
    have : 0 ≤ ∫ y, Ψ y ^ 2 - 2 * t * Ψ y + t * t ∂ν := integral_nonneg fun y => by
      have := sq_nonneg (Ψ y - t); simp only [Pi.zero_apply]; linarith
    rw [(quad ν h2 _ _).2] at this
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

theorem numbers {m A A' P P' x k : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hP : 0 ≤ P)
    (h1 : A ^ 2 ≤ m * P) (h2 : A' ^ 2 ≤ (1 - m) * P') (hV : (A + A') ^ 2 ≤ P + P') (hx : 0 < x) (hx1 : x < 1)
    (hk : √m + √(1 - m) ≤ k) : m * (P + P') ≤ 1 / (1 - x) * P + k ^ 2 / x * (P + P' - (A + A') ^ 2) := by
  set V := P + P' - (A + A') ^ 2 with hVd
  have hV0 : 0 ≤ V := sub_nonneg.2 hV
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  rcases hm0.eq_or_lt with rfl | hm
  · rw [zero_mul]; positivity
  have hu : (m * (A + A') - A) ^ 2 ≤ m * (1 - m) * V := by
    have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hm1)
    have a2 := mul_le_mul_of_nonneg_left h2 hm0
    rw [hVd]; nlinarith
  obtain ⟨p, hp0, rfl⟩ : ∃ p, 0 < p ∧ m = p ^ 2 := ⟨√m, sqrt_pos.2 hm, (sq_sqrt hm0).symm⟩
  rw [sqrt_sq hp0.le] at hk
  set q := √(1 - p ^ 2)
  have hq0 : 0 ≤ q := sqrt_nonneg _
  have hq : q ^ 2 = 1 - p ^ 2 := sq_sqrt (sub_nonneg.2 hm1)
  obtain ⟨v, hv0, hv⟩ : ∃ v, 0 ≤ v ∧ V = v ^ 2 := ⟨√V, sqrt_nonneg _, (sq_sqrt hV0).symm⟩
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ P = s ^ 2 := ⟨√P, sqrt_nonneg _, (sq_sqrt hP).symm⟩
  have b1 : A ≤ p * s := abs_le_of_sq_le_sq' (by rw [mul_pow]; exact h1) (by positivity) |>.2
  have b2 : p ^ 2 * (A + A') - A ≤ p * q * v :=
    abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, hq, ← hv]; exact hu) (by positivity) |>.2
  have b3 : p * (A + A') ≤ s + q * v := le_of_mul_le_mul_left (by nlinarith) hp0
  have b4 : p * (A + A') + p * v ≤ s + k * v := by nlinarith
  have b5 : p ^ 2 * (s ^ 2 + P') ≤ (s + k * v) ^ 2 := by
    have e : s ^ 2 + P' = (A + A') ^ 2 + v ^ 2 := by rw [← hv, hVd]; ring
    have : 0 ≤ p * (A + A') * (p * v) := by positivity
    calc _ ≤ (p * (A + A') + p * v) ^ 2 := by rw [e]; nlinarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity) b4 2
  refine b5.trans ?_
  rw [hv, ← sub_nonneg]
  have : 1 / (1 - x) * s ^ 2 + k ^ 2 / x * v ^ 2 - (s + k * v) ^ 2 = (x * s - (1 - x) * (k * v)) ^ 2 / (x * (1 - x)) := by
    field_simp; ring
  rw [this]; positivity

theorem pairs (μ : Measure Y) [IsProbabilityMeasure μ] {Ψ : Y → ℝ} (h2 : MemLp Ψ 2 μ) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal ((Ψ y - Ψ y') ^ 2) ∂μ ∂μ = ENNReal.ofReal (2 * (∫ y, Ψ y ^ 2 ∂μ - (∫ y, Ψ y ∂μ) ^ 2)) := by
  have e0 : ∀ t y, (t - Ψ y) ^ 2 = Ψ y ^ 2 - 2 * t * Ψ y + t * t := fun t y => by ring
  have n0 : ∀ t y, 0 ≤ Ψ y ^ 2 - 2 * t * Ψ y + t * t := fun t y => e0 t y ▸ sq_nonneg _
  have inner : ∀ t : ℝ, ∫ y, Ψ y ^ 2 - 2 * t * Ψ y + t * t ∂μ = t ^ 2 - (2 * ∫ y, Ψ y ∂μ) * t + ∫ y, Ψ y ^ 2 ∂μ :=
    fun t => by rw [(quad μ h2 _ _).2, probReal_univ]; ring
  have e1 : ∀ y, ∫⁻ y', ENNReal.ofReal ((Ψ y - Ψ y') ^ 2) ∂μ =
      ENNReal.ofReal (Ψ y ^ 2 - (2 * ∫ y, Ψ y ∂μ) * Ψ y + ∫ y, Ψ y ^ 2 ∂μ) := fun y => by
    simp_rw [e0]
    rw [← inner, ofReal_integral_eq_lintegral_ofReal (quad μ h2 _ _).1 (ae_of_all _ (n0 _))]
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal (quad μ h2 _ _).1
    (ae_of_all _ fun y => by simp only [← inner]; exact integral_nonneg (n0 _)), (quad μ h2 _ _).2, probReal_univ]
  congr 1; ring

/-- The mean square, times the chance of `S`, against the mean square on `S` and the variance. -/
theorem point (μ : Measure Y) [IsProbabilityMeasure μ] {Ψ : Y → ℝ} (h0 : ∀ y, 0 ≤ Ψ y) (h2 : MemLp Ψ 2 μ) {S : Set Y}
    (hS : MeasurableSet S) {x k : ℝ} (hx : 0 < x) (hx1 : x < 1) (hk : √(μ.real S) + √(1 - μ.real S) ≤ k) :
    ENNReal.ofReal (μ.real S) * ∫⁻ y, ENNReal.ofReal (Ψ y ^ 2) ∂μ ≤
      ENNReal.ofReal (1 / (1 - x)) * ∫⁻ y in S, ENNReal.ofReal (Ψ y ^ 2) ∂μ +
        ENNReal.ofReal (k ^ 2 / (2 * x)) * ∫⁻ y, ∫⁻ y', ENNReal.ofReal ((Ψ y - Ψ y') ^ 2) ∂μ ∂μ := by
  have h1 : Integrable Ψ μ := h2.integrable one_le_two
  have a1 := sq_mean_le (μ.restrict S) (h2.restrict S)
  have a2 := sq_mean_le (μ.restrict Sᶜ) (h2.restrict Sᶜ)
  have a3 := sq_mean_le μ h2
  rw [measureReal_restrict_apply_univ] at a1 a2
  rw [probReal_compl_eq_one_sub hS] at a2
  rw [probReal_univ, one_mul] at a3
  have e1 := integral_add_compl hS h1
  have e2 := integral_add_compl hS h2.integrable_sq
  have hP : 0 ≤ ∫ y in S, Ψ y ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have := numbers measureReal_nonneg measureReal_le_one (integral_nonneg h0) (integral_nonneg h0) hP a1 a2
    (by rwa [e1, e2]) hx hx1 hk
  rw [e1, e2] at this
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  rw [pairs μ h2, ← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (h2.restrict S).integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (by linarith))]
  refine ENNReal.ofReal_le_ofReal (this.trans_eq ?_)
  field_simp

end LowerBounds.Reject.Masked.Early
