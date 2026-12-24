import EarnedNearer.Proof.Defs
import RimeCapped.Proof.Prices.Narrowing
import RimeCapped.Proof.Prices.Mixture
/-! # A density that is narrowed a little in one direction -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
open Smoothing RimeCapped.Shifted
variable {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι] (A : Matrix k ι Fq) {U d : ι → ℝ}

/-- The narrowed coset sum is a normal mean of modulated coset sums, so each bound B on the shifted dual sums bounds it in the mean. -/
theorem narrowed_of (hU : ∀ i, 0 < U i) {K : ℝ} (k0 : 0 ≤ K) {B : ℝ → ℝ} (iB : Integrable B (gaussianReal 0 1))
    (hB : ∀ g, dualSum A U (fun i => √K * g * (d i / U i) / (2 * π)) ≤ B g) (μ : ι → ℝ) (w : k → Fq) :
    vol k * ∑' x : ι → ℤ, (if A *ᵥ red x = w then wt U μ x * exp (-K * (∑ i, (x i - μ i) * d i / U i) ^ 2 / 2) else 0) ≤
      ∫ g, B g ∂gaussianReal 0 1 := by
  set s : (ι → ℤ) → ℝ := fun x => √K * ∑ i, (x i - μ i) * d i / U i with hs
  set F : (ι → ℤ) → ℝ → ℂ := fun x g =>
    ((if A *ᵥ red x = w then wt U μ x else 0 : ℝ) : ℂ) * Complex.exp (s x * g * Complex.I) with hF
  have c0 (x : ι → ℤ) : 0 ≤ (if A *ᵥ red x = w then wt U μ x else 0) := by split_ifs; exacts [wt_nonneg U μ x, le_rfl]
  have nF (x g) : ‖F x g‖ = if A *ᵥ red x = w then wt U μ x else 0 := by
    rw [hF, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg (c0 x)]
  have sum := hasSum_integral_of_summable_integral_norm (μ := gaussianReal 0 1) (F := F)
    (fun x => .of_bound (by fun_prop) _ (ae_of_all _ fun g => (nF x g).le)) (by
      simp only [nF, integral_const, probReal_univ, one_smul]
      exact (summable_wt hU μ).of_nonneg_of_le c0 fun x => by split_ifs; exacts [le_rfl, wt_nonneg U μ x])
  have e1 (x) : ∫ g, F x g ∂gaussianReal 0 1 = ((if A *ᵥ red x = w then
      wt U μ x * exp (-K * (∑ i, (x i - μ i) * d i / U i) ^ 2 / 2) else 0 : ℝ) : ℂ) := by
    rw [hF, integral_const_mul, mean_wave, ← Complex.ofReal_mul, hs, mul_pow, sq_sqrt k0, ite_mul, zero_mul, neg_mul]
  have e2 (g : ℝ) : ‖∑' x, F x g‖ = ‖waveSum A U μ (fun i => √K * g * (d i / U i) / (2 * π)) w‖ := by
    refine .trans (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] : _ =
      ‖Complex.exp ((√K * g * ∑ i, μ i * d i / U i : ℝ) * Complex.I) * ∑' x, F x g‖) ?_
    rw [waveSum, ← tsum_mul_left]
    refine congrArg _ (tsum_congr fun x => ?_)
    simp only [hF, wave]
    split_ifs
    · rw [prod_mul_distrib, ← Complex.exp_sum, wt, Complex.ofReal_prod, mul_left_comm, ← Complex.exp_add, hs]
      congr 2
      push_cast
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
      field_simp
      ring
    · simp
  have hQ : 0 < vol k := vol_pos
  have b := norm_integral_le_of_norm_le (μ := gaussianReal 0 1) (f := fun g => (vol k : ℝ) • ∑' x, F x g)
    iB (ae_of_all _ fun g => by
      rw [norm_smul, norm_of_nonneg hQ.le, e2]
      exact (norm_waveSum_le A hU μ _ w).trans (hB g))
  rw [integral_smul, ← sum.tsum_eq] at b
  simp only [e1] at b
  rw [← Complex.ofReal_tsum, norm_smul, norm_of_nonneg hQ.le, Complex.norm_real] at b
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hQ.le).trans b

theorem integrable_bell {z : ℝ} (z0 : 0 < z) : Integrable (fun g : ℝ => exp (-((1 / z - 1) * g ^ 2 / 2))) (gaussianReal 0 1) :=
  Integrable.of_integral_ne_zero (by rw [mean_bell z0]; exact (sqrt_pos.2 z0).ne')

/-- If the narrowed variance stays well above the share s, the error stays a multiple of ε. -/
theorem narrowed_wide (hU : ∀ i, 0 < U i) (hd : ip U d d = 1) {s ε z : ℝ} (s0 : 0 < s) (s1 : s < 1)
    (hε : epsM A (fun j => dualVar (s * U j)) ≤ ε) (z0 : 1 / 3 ≤ z) (z1 : z ≤ 1) (h2 : (1 / z - 1) * (s / (1 - s)) ≤ 2 / 3)
    (μ : ι → ℝ) (w : k → Fq) :
    vol k * ∑' x : ι → ℤ, (if A *ᵥ red x = w then wt U μ x * exp (-(1 / z - 1) * (∑ i, (x i - μ i) * d i / U i) ^ 2 / 2) else 0) ≤
      √z * (1 + 3 * ε) := by
  have zp : 0 < z := lt_of_lt_of_le (by norm_num) z0
  have k0 : 0 ≤ 1 / z - 1 := sub_nonneg.2 (one_le_one_div zp z1)
  have e0 : 0 ≤ epsM A (fun j => dualVar (s * U j)) := (abs_nonneg _).trans (coset_bound A (fun i => mul_pos s0 (hU i)) 0 0)
  have ε0 : 0 ≤ ε := e0.trans hε
  have i1 := integrable_bell zp
  have i2 := (integrable_bell (z := 3) (by norm_num)).const_mul ε
  refine (narrowed_of A hU k0 (i1.add i2) (fun g => ?_) μ w).trans ?_
  · have e : 2 * π ^ 2 * ∑ i, U i * (√(1 / z - 1) * g * (d i / U i) / (2 * π)) ^ 2 = (1 / z - 1) * g ^ 2 / 2 := by
      refine .trans ?_ ((congrArg ((1 / z - 1) * g ^ 2 / 2 * ·) hd).trans (mul_one _))
      rw [ip, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have := (hU i).ne'
      rw [div_pow, mul_pow, mul_pow, sq_sqrt k0]
      field_simp
    refine (dualSum_near A hU s0 s1 _).trans ?_
    rw [e, Pi.add_apply, mul_comm ε]
    refine add_le_add le_rfl (mul_le_mul (exp_le_exp.2 ?_) hε e0 (exp_pos _).le)
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg g)]
  · rw [integral_add' i1 i2, mean_bell zp, integral_const_mul, mean_bell (by norm_num), mul_add, mul_one]
    have : √3 ≤ √z * 3 := by
      rw [show (3 : ℝ) = √(3 ^ 2) by rw [sqrt_sq (by norm_num)], ← sqrt_mul zp.le, sqrt_sq (by norm_num)]
      exact sqrt_le_sqrt (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this ε0]

omit [Fintype k] [DecidableEq k] in
theorem phi_add (U x y : ι → ℝ) : phi U (fun j => x j + y j) = phi U x * exp (-ip U x y - ip U y y / 2) := by
  simp only [phi, ip, dens_add, prod_mul_distrib, ← exp_sum, sum_sub_distrib, sum_neg_distrib, sum_div]

omit [DecidableEq k] in
/-- From a bound on narrowed coset sums at all centres to a bound on the translates along d. -/
theorem proj_le (hU : ∀ i, 0 < U i) (hd : ip U d d = 1) {z C : ℝ} (z0 : 0 < z) (z1 : z ≤ 1) (w : k → Fq)
    (h : ∀ μ : ι → ℝ, vol k * ∑' x : ι → ℤ,
      (if A *ᵥ red x = w then wt U μ x * exp (-(1 / z - 1) * (∑ i, (x i - μ i) * d i / U i) ^ 2 / 2) else 0) ≤ √z * C)
    (u : ι → ℝ) (t : ℝ) :
    ∑' y : ι → ℤ, ENNReal.ofReal (RimeCapped.dens z (-ip U (fun j => y j + u j) d - t) *
      (weight A U u w y * (√(2 * π) * exp (ip U (fun j => y j + u j) d ^ 2 / 2)))) ≤ .ofReal (C / vol k) := by
  have r0 : 0 < √z := sqrt_pos.2 z0
  have k0 : 0 ≤ 1 / z - 1 := sub_nonneg.2 (one_le_one_div z0 z1)
  set μ : ι → ℝ := fun j => -(u j + t * d j) with hμ
  set T : (ι → ℤ) → ℝ := fun x =>
    if A *ᵥ red x = w then wt U μ x * exp (-(1 / z - 1) * (∑ i, (x i - μ i) * d i / U i) ^ 2 / 2) else 0 with hT
  have T0 (x) : 0 ≤ T x := by
    simp only [hT]; split_ifs; exacts [mul_nonneg (wt_nonneg _ _ _) (exp_pos _).le, le_rfl]
  have sT : Summable T := (summable_wt hU μ).of_nonneg_of_le T0 fun x => by
    simp only [hT]; split_ifs
    · refine mul_le_of_le_one_right (wt_nonneg _ _ _) (exp_le_one_iff.2 ?_)
      rw [neg_mul, neg_div, neg_nonpos]
      exact div_nonneg (mul_nonneg k0 (sq_nonneg _)) zero_le_two
    · exact wt_nonneg _ _ _
  have e (y : ι → ℤ) : RimeCapped.dens z (-ip U (fun j => y j + u j) d - t) *
      (weight A U u w y * (√(2 * π) * exp (ip U (fun j => y j + u j) d ^ 2 / 2))) = T y / √z := by
    simp only [hT, weight]
    split_ifs
    · have a1 : wt U μ y = phi U (fun j => (y j + u j) + t * d j) :=
        prod_congr rfl fun j _ => congrArg (RimeCapped.dens (U j)) (by simp only [hμ]; ring)
      have a2 : ip U (fun j => y j + u j) (fun j => t * d j) = t * ip U (fun j => y j + u j) d := by
        simp only [ip, mul_sum]; exact sum_congr rfl fun j _ => by ring
      have a3 : ip U (fun j => t * d j) (fun j => t * d j) = t * t := by
        refine .trans ?_ ((congrArg (t * t * ·) hd).trans (mul_one _))
        simp only [ip, mul_sum]; exact sum_congr rfl fun j _ => by ring
      have a4 : ∑ i, (y i - μ i) * d i / U i = ip U (fun j => y j + u j) d + t := by
        refine .trans ?_ (congrArg (ip U (fun j => y j + u j) d + ·) ((congrArg (t * ·) hd).trans (mul_one _)))
        simp only [ip, mul_sum, ← sum_add_distrib, hμ]; exact sum_congr rfl fun j _ => by ring
      rw [a1, phi_add U (fun j => y j + u j) (fun j => t * d j), a2, a3, a4, RimeCapped.dens, sqrt_mul (by positivity) z]
      generalize ip U (fun j => y j + u j) d = s
      generalize phi U (fun j => y j + u j) = D
      have : exp (-(t * s) - t * t / 2) * exp (-(1 / z - 1) * (s + t) ^ 2 / 2) =
          exp (-(-s - t) ^ 2 / (2 * z)) * exp (s ^ 2 / 2) := by
        rw [← exp_add, ← exp_add]; exact congrArg exp (by field_simp; ring)
      have r : √(2 * π) ≠ 0 := by positivity
      rw [mul_assoc D, this]
      field_simp
    · simp
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => div_nonneg (T0 y) r0.le) (sT.div_const _), tsum_div_const]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ r0 vol_pos, mul_comm, mul_comm C]
  exact h μ
end EarnedNearer
