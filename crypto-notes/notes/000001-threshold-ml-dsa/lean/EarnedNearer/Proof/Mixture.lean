import EarnedNearer.Proof.Narrowed
/-! # Functions of one coordinate under a Gaussian on a coset -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
open scoped NNReal
variable {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι] (A : Matrix k ι Fq) {U d : ι → ℝ}

omit [DecidableEq k] in
theorem dens_one_weight (u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) : RimeCapped.dens 1 (-ip U (fun j => y j + u j) d) *
    (weight A U u w y * (√(2 * π) * exp (ip U (fun j => y j + u j) d ^ 2 / 2))) = weight A U u w y := dens_one_mul _ _
omit [DecidableEq k] in
theorem lifted_nonneg (u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) :
    0 ≤ weight A U u w y * (√(2 * π) * exp (ip U (fun j => y j + u j) d ^ 2 / 2)) :=
  mul_nonneg (weight_nonneg _ _ _ _ _) (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)

/-- A convex function of one coordinate, by a mixture of densities that are narrowed to the share z. -/
theorem ramp_sum (hU : ∀ j, 0 < U j) (hd : ip U d d = 1) {ζ z g0 ε : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) (z0 : 0 < z) (z1 : z < 1) (g00 : 0 < g0)
    (hε : epsM A (fun j => dualVar (ζ * U j)) ≤ ε) {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (H0 : ∀ x, 0 ≤ H x) (u : ι → ℝ) (w : k → Fq) :
    ∑' y : ι → ℤ, ENNReal.ofReal (weight A U u w y * H (-ip U (fun j => y j + u j) d)) ≤
      .ofReal ((1 + (ε * exp (ζ * g0 ^ 2 / (2 * (1 - ζ))) + (1 + ε) * (gaussianReal 0 1).real {x | g0 * √z < |x|}) / √z) / vol k) *
        ∫⁻ x, .ofReal (H (x / √(1 - z))) ∂gaussianReal 0 1 := by
  have r0 : 0 < √z := sqrt_pos.2 z0
  have key := mixture_tsum (α := ι → ℤ) (ξ := fun y => -ip U (fun j => y j + u j) d) (lifted_nonneg A u w) hH H0 z0 z1
    (proj_le A hU hd z0 z1.le w (C := 1 + (ε * exp (ζ * g0 ^ 2 / (2 * (1 - ζ))) +
      (1 + ε) * (gaussianReal 0 1).real {x | g0 * √z < |x|}) / √z) (fun μ => by
        rw [mul_add, mul_one, mul_div_cancel₀ _ r0.ne']
        exact Shifted.narrowed_le A hU h0 h1 z0 z1 g00 hε hd μ w) u)
  refine le_of_eq_of_le (tsum_congr fun y => ?_) key
  rw [dens_one_weight, mul_comm]

theorem lintegral_std (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂gaussianReal 0 1 = ∫⁻ x, .ofReal (RimeCapped.dens 1 x) * F x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, gaussianPDF, pdf_eq_dens, NNReal.coe_one, sub_zero]
theorem lintegral_dens {z : ℝ} (z0 : 0 < z) (t : ℝ) : ∫⁻ x, ENNReal.ofReal (RimeCapped.dens z (x - t)) = 1 := by
  lift z to ℝ≥0 using z0.le
  simp only [← pdf_eq_dens]
  exact lintegral_gaussianPDF_eq_one t (NNReal.coe_pos.1 z0).ne'

/-- A mixture of functions whose products with the normal density are translates of one narrower density. -/
theorem mixture_param {α Ω : Type} [Countable α] [MeasurableSpace Ω] (l : Measure Ω) [SFinite l] {ξ f : α → ℝ}
    {G : Ω → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {z : ℝ} (z0 : 0 < z)
    (hK : ∀ a, ∃ (K : ℝ≥0∞) (t : ℝ), ∀ x, .ofReal (RimeCapped.dens 1 x) * G a x = K * .ofReal (RimeCapped.dens z (x - t)))
    {C : ℝ≥0∞} (hC : ∀ t, ∑' r, ENNReal.ofReal (RimeCapped.dens z (ξ r - t) * f r) ≤ C) :
    ∑' r, ENNReal.ofReal (RimeCapped.dens 1 (ξ r) * f r) * ∫⁻ a, G a (ξ r) ∂l ≤ C * ∫⁻ x, ∫⁻ a, G a x ∂l ∂gaussianReal 0 1 := by
  have m1 (x : ℝ) : Measurable fun a => G a x := hG.comp (measurable_id.prodMk measurable_const)
  have m2 (a : Ω) : Measurable (G a) := hG.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_lintegral_swap hG.aemeasurable, ← lintegral_const_mul _ hG.lintegral_prod_right]
  simp only [← lintegral_const_mul _ (m1 _)]
  rw [← lintegral_tsum fun r => ((m1 _).const_mul _).aemeasurable]
  refine lintegral_mono fun a => ?_
  obtain ⟨K, t, h⟩ := hK a
  have e : ∫⁻ x, G a x ∂gaussianReal 0 1 = K := by
    have m : Measurable fun x => ENNReal.ofReal (RimeCapped.dens z (x - t)) := by unfold RimeCapped.dens; fun_prop
    rw [lintegral_std _ (m2 a)]
    simp only [h]
    rw [lintegral_const_mul _ m, lintegral_dens z0, mul_one]
  dsimp only
  rw [e, mul_comm C]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (hC t) K)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun r => ?_
  rw [ENNReal.ofReal_mul (dens_nonneg _ _), ENNReal.ofReal_mul (dens_nonneg _ _), mul_right_comm, h, mul_assoc]

theorem smooth_eq {H : ℝ → ℝ≥0∞} (hH : Measurable H) (c b : ℝ) {b' : ℝ} (hb' : 0 < b') (x : ℝ) :
    ∫⁻ n, H (c + b * x + b' * n) ∂gaussianReal 0 1 = ∫⁻ n, .ofReal (RimeCapped.dens 1 (n - b / b' * x)) * H (c + b' * n) := by
  rw [lintegral_std _ (by fun_prop), ← lintegral_sub_right_eq_self _ (b / b' * x)]
  refine lintegral_congr fun n => ?_
  congr 2
  field_simp
  ring
theorem three_dens (β n n' x : ℝ) : RimeCapped.dens 1 x * (RimeCapped.dens 1 (n - β * x) * RimeCapped.dens 1 (n' - β * x)) =
    RimeCapped.dens 1 n * RimeCapped.dens 1 n' * exp ((β * (n + n')) ^ 2 / (1 + 2 * β ^ 2) / 2) * √(1 / (1 + 2 * β ^ 2)) *
      RimeCapped.dens (1 / (1 + 2 * β ^ 2)) (x - β * (n + n') / (1 + 2 * β ^ 2)) := by
  have p : 0 < 1 + 2 * β ^ 2 := by positivity
  have r : √(2 * π) ≠ 0 := by positivity
  have r' : √(1 / (1 + 2 * β ^ 2)) ≠ 0 := by positivity
  simp only [RimeCapped.dens, mul_one]
  rw [sqrt_mul (by positivity) (1 / (1 + 2 * β ^ 2))]
  have : exp (-x ^ 2 / 2) * exp (-(n - β * x) ^ 2 / 2) * exp (-(n' - β * x) ^ 2 / 2) = exp (-n ^ 2 / 2) * exp (-n' ^ 2 / 2) *
      exp ((β * (n + n')) ^ 2 / (1 + 2 * β ^ 2) / 2) * exp (-(x - β * (n + n') / (1 + 2 * β ^ 2)) ^ 2 / (2 * (1 / (1 + 2 * β ^ 2)))) := by
    simp only [← exp_add]; exact congrArg exp (by field_simp; ring)
  generalize √(1 / (1 + 2 * β ^ 2)) = R at r' ⊢
  generalize √(2 * π) = P at r ⊢
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_assoc, this]
  generalize exp (-n ^ 2 / 2) = E1, exp (-n' ^ 2 / 2) = E2, exp ((β * (n + n')) ^ 2 / (1 + 2 * β ^ 2) / 2) = E3,
    exp (-(x - β * (n + n') / (1 + 2 * β ^ 2)) ^ 2 / (2 * (1 / (1 + 2 * β ^ 2)))) = E4
  field_simp

/-- One factor of the square, as a function of the point n and the coordinate x. -/
def kernel (H : ℝ → ℝ≥0∞) (c b' β n x : ℝ) : ℝ≥0∞ := .ofReal (RimeCapped.dens 1 (n - β * x)) * H (c + b' * n)
theorem measurable_kernel {H : ℝ → ℝ≥0∞} (hH : Measurable H) (c b' β : ℝ) : Measurable fun p : ℝ × ℝ => kernel H c b' β p.1 p.2 := by
  have m : Measurable (RimeCapped.dens 1) := by unfold RimeCapped.dens; fun_prop
  exact (m.comp (measurable_fst.sub (measurable_snd.const_mul β))).ennreal_ofReal.mul
    (hH.comp ((measurable_fst.const_mul b').const_add c))
theorem square_eq {H : ℝ → ℝ≥0∞} (hH : Measurable H) (c b : ℝ) {b' : ℝ} (hb' : 0 < b') (x : ℝ) :
    (∫⁻ n, H (c + b * x + b' * n) ∂gaussianReal 0 1) ^ 2 =
      ∫⁻ a : ℝ × ℝ, kernel H c b' (b / b') a.1 x * kernel H c b' (b / b') a.2 x ∂(volume.prod volume) := by
  have m : Measurable fun n => kernel H c b' (b / b') n x :=
    (measurable_kernel hH c b' (b / b')).comp (f := fun n : ℝ => (n, x)) (measurable_id.prodMk measurable_const)
  rw [smooth_eq hH c b hb', lintegral_prod_mul m.aemeasurable m.aemeasurable, pow_two]
  rfl
theorem kernel_pair (H : ℝ → ℝ≥0∞) (c b' β : ℝ) (a : ℝ × ℝ) : ∃ (K : ℝ≥0∞) (t : ℝ), ∀ x,
    .ofReal (RimeCapped.dens 1 x) * (kernel H c b' β a.1 x * kernel H c b' β a.2 x) =
      K * .ofReal (RimeCapped.dens (1 / (1 + 2 * β ^ 2)) (x - t)) := by
  refine ⟨H (c + b' * a.1) * H (c + b' * a.2) * .ofReal (RimeCapped.dens 1 a.1 * RimeCapped.dens 1 a.2 *
    exp ((β * (a.1 + a.2)) ^ 2 / (1 + 2 * β ^ 2) / 2) * √(1 / (1 + 2 * β ^ 2))), β * (a.1 + a.2) / (1 + 2 * β ^ 2), fun x => ?_⟩
  rw [mul_assoc (_ * _), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)) (exp_pos _).le)
    (sqrt_nonneg _)), ← three_dens, ENNReal.ofReal_mul (dens_nonneg _ _), ENNReal.ofReal_mul (dens_nonneg _ _), kernel, kernel]
  ring

/-- The square of a smoothed function of one coordinate is a mixture of densities that are narrowed to the share 1 / (1 + 2 b² / b'²). -/
theorem square_sum (hU : ∀ j, 0 < U j) (hd : ip U d d = 1) {s ε c b b' : ℝ} (s0 : 0 < s) (s1 : s < 1)
    (hε : epsM A (fun j => dualVar (s * U j)) ≤ ε) (hb' : 0 < b') (h1 : b ^ 2 ≤ b' ^ 2) (h2 : 3 * s * b ^ 2 ≤ (1 - s) * b' ^ 2)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) (u : ι → ℝ) (w : k → Fq) :
    ∑' y : ι → ℤ, ENNReal.ofReal (weight A U u w y) * (∫⁻ n, H (c + b * -ip U (fun j => y j + u j) d + b' * n) ∂gaussianReal 0 1) ^ 2 ≤
      .ofReal ((1 + 3 * ε) / vol k) * ∫⁻ x, (∫⁻ n, H (c + b * x + b' * n) ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 := by
  have b2 : 0 < b' ^ 2 := pow_pos hb' 2
  have β1 : (b / b') ^ 2 ≤ 1 := by rw [div_pow, div_le_one b2]; exact h1
  have β2 : 3 * s * (b / b') ^ 2 ≤ 1 - s := by rw [div_pow, ← mul_div_assoc, div_le_iff₀ b2]; exact h2
  simp only [square_eq hH c b hb']
  generalize b / b' = β at β1 β2 ⊢
  have p : 0 < 1 + 2 * β ^ 2 := by positivity
  have z0 : 0 < 1 / (1 + 2 * β ^ 2) := by positivity
  have z1 : 1 / (1 + 2 * β ^ 2) ≤ 1 := (div_le_one p).2 (by nlinarith [sq_nonneg β])
  have mg := measurable_kernel hH c b' β
  have mG : Measurable (Function.uncurry fun (a : ℝ × ℝ) (x : ℝ) => kernel H c b' β a.1 x * kernel H c b' β a.2 x) :=
    (mg.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (measurable_fst.fst.prodMk measurable_snd)).mul
      (mg.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)) (measurable_fst.snd.prodMk measurable_snd))
  have z3 : (1 / (1 / (1 + 2 * β ^ 2)) - 1) * (s / (1 - s)) ≤ 2 / 3 := by
    rw [one_div_one_div, add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ (sub_pos.2 s1)]; linarith
  have hC := proj_le A hU hd z0 z1 w
    (fun μ => narrowed_wide A hU hd s0 s1 hε (one_div_le_one_div_of_le p (by linarith)) z1 z3 μ w) u
  have key := mixture_param (volume.prod volume : Measure (ℝ × ℝ)) mG z0 (kernel_pair H c b' β) hC
  refine le_of_eq_of_le (tsum_congr fun y => ?_) key
  rw [dens_one_weight]
end EarnedNearer
