import RimeCapped.Proof.Check.Squares
import RimeCapped.Statement.Constants
import Common.Tools.SpectrumNine
import Common.Tools.Ring
import Common.Ladder.Proof.Convolve
/-! # The mean of exp(χ ν² - excess) over a piece is at most twice that over a real Gaussian -/
noncomputable section
namespace RimeCapped.Check
open Classical Finset MeasureTheory ProbabilityTheory Real Common Common.Subgaussian Common.Spectrum Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice}

/-- A linear form on both parts is a weighted sum of the coefficients. -/
theorem linear_eq (l : Centre →ₗ[ℝ] ℝ) : ∃ a : Centre, ∀ y : Centre, l y = ∑ i, a.1 i * y.1 i + ∑ p, a.2 p * y.2 p := by
  refine ⟨(fun i => l.comp (.inl ..) fun j => if i = j then 1 else 0, fun i => l.comp (.inr ..) fun j => if i = j then 1 else 0), fun y => ?_⟩
  have e : l y = l.comp (.inl ..) y.1 + l.comp (.inr ..) y.2 := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [e, LinearMap.pi_apply_eq_sum_univ (l.comp (.inl ..)), LinearMap.pi_apply_eq_sum_univ (l.comp (.inr ..))]
  simp only [smul_eq_mul, mul_comm]

instance (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance

theorem tilt_pair {p1 p2 : PMF ℤ} {f : ℤ → ℝ} {C : ℝ≥0∞} (σ1 : 0 < ρ.σ1) (σ2 : 0 < ρ.σ2) (ϑ1 : 0 ≤ ρ.ϑ1) (ϑ2 : 0 ≤ ρ.ϑ2)
    (h1 : TiltAt p1 f (ρ.σ1 ^ 2) ρ.ϑ1 C) (h2 : TiltAt p2 f (ρ.σ2 ^ 2) ρ.ϑ2 C) (l : Centre →ₗ[ℝ] ℝ) :
    mean (indep₂ (fun _ => p1) fun _ => p2) (fun x => .ofReal (exp (-ρ.excess (fun i => f (x.1 i), fun i => f (x.2 i)) +
      l (fun i => f (x.1 i), fun i => f (x.2 i))))) ≤
      C ^ 2816 * ∫⁻ y, .ofReal (exp (-ρ.excess y + l y)) ∂(normal 5 ρ.σ1).prod (normal 6 ρ.σ2) := by
  obtain ⟨a, ha⟩ := linear_eq l
  have e (y : Centre) : ENNReal.ofReal (exp (-ρ.excess y + l y)) = .ofReal (exp ρ.B) *
      (.ofReal (exp (∑ i, (-ρ.ϑ1 * y.1 i ^ 2 + a.1 i * y.1 i))) * .ofReal (exp (∑ i, (-ρ.ϑ2 * y.2 i ^ 2 + a.2 i * y.2 i)))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ha, excess, energy, energy,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    congr 2; ring
  simp only [e]
  rw [Gauss.mean_indep₂, lintegral_const_mul _ (by fun_prop), lintegral_prod_mul
    (f := fun y : Vec 5 ℝ => .ofReal (exp (∑ i, (-ρ.ϑ1 * y i ^ 2 + a.1 i * y i))))
    (g := fun y : Vec 6 ℝ => .ofReal (exp (∑ i, (-ρ.ϑ2 * y i ^ 2 + a.2 i * y i)))) (by fun_prop) (by fun_prop)]
  simp only [mean_mul, mean_mul_const]
  rw [mul_left_comm (C ^ 2816), show 2816 = 5 * 256 + 6 * 256 from rfl, pow_add, mul_mul_mul_comm]
  exact mul_le_mul_right (mul_le_mul' (tilt_block σ1 ϑ1 h1 a.1) (tilt_block σ2 ϑ2 h2 a.2)) _

/-- The shift as a linear map. -/
def shiftMap (ρ : Row) (c : Challenge) : Centre →ₗ[ℝ] Centre where
  toFun := ρ.shift c
  map_add' x y := by simp only [shift, turn, Prod.fst_add, Prod.snd_add, scale_add, smul_add, Prod.mk_add_mk]
  map_smul' r x := by simp only [shift, turn, Prod.smul_fst, Prod.smul_snd, scale_smul, smul_comm r, RingHom.id_apply, Prod.smul_mk]

theorem var_pos (F : Fit ρ κ) (I : Places ρ.m) (p : Place) : 0 < var I p := by
  unfold var; split_ifs <;> linarith [F.variances.2.1, F.variances.2.2]

/-- The value χ ν² is half a sum of squares of linear forms. -/
theorem nu_squares (F : Fit ρ κ) (I : Places ρ.m) (c : Challenge) :
    ∃ L : Fin (5 * 256) ⊕ Place → Centre →ₗ[ℝ] ℝ, ∀ y, ρ.χ * nu I c y ^ 2 = ∑ k, L k y ^ 2 / 2 := by
  have χ := F.pieces.2.2.1
  have V := F.variances.1
  have v := var_pos F I
  refine ⟨Sum.elim (fun i => √(2 * ρ.χ / ρ.V1) • (LinearMap.proj i ∘ₗ .fst .. ∘ₗ shiftMap ρ c))
    fun p => √(2 * ρ.χ / var I p) • (LinearMap.proj p ∘ₗ .snd .. ∘ₗ shiftMap ρ c), fun y => ?_⟩
  rw [nu, Row.inner, sq_sqrt (add_nonneg (sum_nonneg fun i _ => div_nonneg (mul_self_nonneg _) V.le)
    (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (v p).le)), Fintype.sum_sum_type, mul_add, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun p _ => ?_)
  · show _ = (√(2 * ρ.χ / ρ.V1) * (ρ.shift c y).1 i) ^ 2 / 2
    rw [mul_pow, sq_sqrt (by positivity)]; ring
  · show _ = (√(2 * ρ.χ / var I p) * (ρ.shift c y).2 p) ^ 2 / 2
    rw [mul_pow, sq_sqrt (by have := v p; positivity)]; ring

theorem delta_pow : ENNReal.ofReal (1 + Gauss.delta 1) ^ 2816 ≤ 2 := by
  have d : Gauss.delta 1 ≤ (2 : ℝ) ^ (-(20 : ℝ)) :=
    Gauss.delta_le_rpow one_pos (by linarith [Gauss.pi_sq_gt]) (by linarith [Gauss.pi_sq_gt, log_two_lt_d9])
  have d0 := Gauss.delta_nonneg 1
  rw [rpow_neg zero_le_two, show (20 : ℝ) = (20 : ℕ) by norm_num, rpow_natCast] at d
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) (show _ ≤ exp (Gauss.delta 1) by linarith [add_one_le_exp (Gauss.delta 1)]) _).trans ?_)
  rw [← exp_nat_mul, ← exp_log two_pos]
  exact exp_le_exp.2 (by push_cast; linarith [log_two_gt_d9])

/-- All exponentials of linear forms, under the tilt by the test of norms. -/
theorem piece_linear (F : Fit ρ κ) (l : Centre →ₗ[ℝ] ℝ) :
    mean ρ.piece (fun x => .ofReal (exp (-ρ.excess (real x) + l (real x)))) ≤
      2 * ∫⁻ y, .ofReal (exp (-ρ.excess y + l y)) ∂(normal 5 ρ.σ1).prod (normal 6 ρ.σ2) := by
  obtain ⟨σ1, σ2, -, ϑ1, ϑ2, h⟩ := F.pieces
  unfold piece
  split_ifs at h ⊢ with hs
  · obtain ⟨v1, v2, -, -, t1, t2⟩ := h
    have nine : TiltAt (interval (-4) 8) (fun z => (z : ℝ)) (20 / 3) 0 1 := by
      have := tiltAt_nine (w := 1) (μ := 0) (m := 0) le_rfl (by simp) (by norm_num)
      norm_num [nineVar] at this
      exact this
    have := tilt_pair σ1 σ2 ϑ1 ϑ2 (v1 ▸ t1 ▸ nine) (v2 ▸ t2 ▸ nine) l
    rw [one_pow, one_mul] at this
    have e (x : Pair) : real ((1024 : ℤ) • x) = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ)) := by
      ext i <;> simp [real]
    rw [mean_map', Ladder.key_eq]
    simp only [e]
    exact this.trans (le_mul_of_one_le_left' one_le_two)
  · have grid {σ ϑ : ℝ} (hσ : 0 < σ) (hϑ : 0 ≤ ϑ) (h : 1 + 2 * ϑ * σ ^ 2 ≤ 2 ^ 20 * σ ^ 2) :
        TiltAt (gauss (1024 * σ)) (fun z => (z : ℝ) / 1024) (σ ^ 2) ϑ (.ofReal (1 + Gauss.delta 1)) := by
      have e : (1 / 1024 : ℝ) ^ 2 * (1024 * σ) ^ 2 = σ ^ 2 := by ring
      have := tiltAt_gauss (s := 1024 * σ) (1 / 1024) one_pos hϑ (by positivity) (by rw [e]; linarith)
      rw [e] at this
      simpa only [one_div_mul_eq_div] using this
    exact (tilt_pair σ1 σ2 ϑ1 ϑ2 (grid σ1 ϑ1 (h (_, _, ρ.pool1) (by simp)).1) (grid σ2 ϑ2 (h (_, _, ρ.pool2) (by simp)).1) l).trans
      (mul_le_mul_left delta_pow _)

theorem moment (F : Fit ρ κ) {I : Places ρ.m} {c : Challenge} (h : Admissible I c) :
    mean ρ.piece (fun x => .ofReal (exp (ρ.χ * nu I c (real x) ^ 2 - ρ.excess (real x)))) ≤ 2 * .ofReal (exp ρ.Ω0) := by
  obtain ⟨L, hL⟩ := nu_squares F I c
  have := squares (h := fun y => -ρ.excess y) (by unfold excess energy; fun_prop)
    (fun l => l.continuous_of_finiteDimensional.measurable) (piece_linear F) L univ 0
  simp only [LinearMap.zero_apply, add_zero, ← hL, neg_add_eq_sub] at this
  exact this.trans (mul_le_mul_right h _)
end RimeCapped.Check
