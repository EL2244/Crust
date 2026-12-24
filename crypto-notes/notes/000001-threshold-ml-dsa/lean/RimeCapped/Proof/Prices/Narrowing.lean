import RimeCapped.Proof.Prices.Modulated
import RimeCapped.Proof.Prices.Cosets
/-! # Lemma 1: a density that is narrowed in one direction

The factor that narrows the density is a normal mean of waves. So the coset sum is a mean of modulated coset sums. -/
noncomputable section
namespace RimeCapped
open Classical Finset Real Matrix Common Smoothing MeasureTheory ProbabilityTheory
namespace Shifted
variable {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]

theorem mean_wave (t : ℝ) : ∫ g : ℝ, Complex.exp (t * g * Complex.I) ∂gaussianReal 0 1 = (exp (-t ^ 2 / 2) : ℝ) := by
  rw [← charFun_apply_real, charFun_gaussianReal]
  push_cast
  congr 1
  ring
theorem mean_bell {z : ℝ} (h0 : 0 < z) : ∫ g, exp (-((1 / z - 1) * g ^ 2 / 2)) ∂gaussianReal 0 1 = √z := by
  have e (g : ℝ) : gaussianPDFReal 0 1 g • exp (-((1 / z - 1) * g ^ 2 / 2)) = (√(2 * π))⁻¹ * exp (-(1 / (2 * z)) * g ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [e]
  rw [integral_const_mul, integral_gaussian, show π / (1 / (2 * z)) = 2 * π * z by field_simp, sqrt_mul (by positivity) z,
    inv_mul_cancel_left₀ (by positivity)]

variable (M : Matrix k ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ζ z g0 ε : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) (z0 : 0 < z) (z1 : z < 1)
  (g00 : 0 < g0) (hε : epsM M (fun i => dualVar (ζ * v i)) ≤ ε) {d : ι → ℝ} (hd : ∑ i, d i * d i / v i = 1)
include hv h0 h1 z0 z1 g00 hε hd
/-- The dual sum at the frequency of the normal value g: the zero vector, the others for a small g, and all for a large g. -/
theorem dualSum_split (g : ℝ) : dualSum M v (fun i => √(1 / z - 1) * g * (d i / v i) / (2 * π)) ≤
    exp (-((1 / z - 1) * g ^ 2 / 2)) + ε * exp (ζ * g0 ^ 2 / (2 * (1 - ζ))) +
      (1 + ε) * Set.indicator {x | g0 * √z < |x|} 1 g := by
  have ε0 : 0 ≤ ε := ((abs_nonneg _).trans (coset_bound M (fun i => mul_pos h0 (hv i)) 0 0)).trans hε
  have k0 : 0 ≤ 1 / z - 1 := sub_nonneg.2 (one_le_one_div z0 z1.le)
  by_cases c : g0 * √z < |g|
  · rw [Set.indicator_of_mem (by exact c), Pi.one_apply, mul_one]
    refine (dualSum_le M hv _).trans (le_add_of_nonneg_of_le (by positivity) (add_le_add le_rfl (le_trans ?_ hε)))
    exact epsM_mono _ (fun i => dualVar_pos (hv i)) fun i => dualVar_anti (mul_pos h0 (hv i))
      (mul_le_of_le_one_left (hv i).le h1.le)
  rw [Set.indicator_of_notMem (by exact c), mul_zero, add_zero]
  have e : 2 * π ^ 2 * ∑ i, v i * (√(1 / z - 1) * g * (d i / v i) / (2 * π)) ^ 2 = (1 / z - 1) * g ^ 2 / 2 := by
    refine .trans ?_ ((congrArg ((1 / z - 1) * g ^ 2 / 2 * ·) hd).trans (mul_one _))
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := (hv i).ne'
    rw [div_pow, mul_pow, mul_pow, sq_sqrt k0]
    field_simp
  refine (dualSum_near M hv h0 h1 _).trans ?_
  rw [e, mul_comm ε]
  refine add_le_add le_rfl (mul_le_mul (exp_le_exp.2 ?_) hε ?_ (exp_pos _).le)
  · have s : g ^ 2 ≤ g0 ^ 2 * z := by
      have := pow_le_pow_left₀ (abs_nonneg g) (not_lt.1 c) 2
      rwa [sq_abs, mul_pow, sq_sqrt z0.le] at this
    have t : (1 / z - 1) * g ^ 2 ≤ g0 ^ 2 := by
      refine (mul_le_mul_of_nonneg_left s k0).trans ?_
      rw [show (1 / z - 1) * (g0 ^ 2 * z) = g0 ^ 2 - g0 ^ 2 * z by field_simp]
      exact sub_le_self _ (by positivity)
    have p : 0 < 1 - ζ := sub_pos.2 h1
    rw [show ζ * g0 ^ 2 / (2 * (1 - ζ)) = g0 ^ 2 / 2 * (ζ / (1 - ζ)) by field_simp]
    gcongr
  · exact (abs_nonneg _).trans (coset_bound M (fun i => mul_pos h0 (hv i)) 0 0)

/-- The narrowed coset sum for any matrix. -/
theorem narrowed_le (μ : ι → ℝ) (w : k → Fq) : (q : ℝ) ^ Fintype.card k * ∑' x : ι → ℤ, (if M *ᵥ red x = w then
      wt v μ x * exp (-(1 / z - 1) * (∑ i, (x i - μ i) * d i / v i) ^ 2 / 2) else 0) ≤
    √z + (ε * exp (ζ * g0 ^ 2 / (2 * (1 - ζ))) + (1 + ε) * (gaussianReal 0 1).real {x | g0 * √z < |x|}) := by
  have k0 : 0 ≤ 1 / z - 1 := sub_nonneg.2 (one_le_one_div z0 z1.le)
  set s : (ι → ℤ) → ℝ := fun x => √(1 / z - 1) * ∑ i, (x i - μ i) * d i / v i with hs
  set F : (ι → ℤ) → ℝ → ℂ := fun x g =>
    ((if M *ᵥ red x = w then wt v μ x else 0 : ℝ) : ℂ) * Complex.exp (s x * g * Complex.I) with hF
  have c0 (x : ι → ℤ) : 0 ≤ (if M *ᵥ red x = w then wt v μ x else 0) := by split_ifs; exacts [wt_nonneg v μ x, le_rfl]
  have nF (x g) : ‖F x g‖ = if M *ᵥ red x = w then wt v μ x else 0 := by
    rw [hF, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg (c0 x)]
  have sum := hasSum_integral_of_summable_integral_norm (μ := gaussianReal 0 1) (F := F)
    (fun x => .of_bound (by fun_prop) _ (ae_of_all _ fun g => (nF x g).le)) (by
      simp only [nF, integral_const, probReal_univ, one_smul]
      exact (summable_wt hv μ).of_nonneg_of_le c0 fun x => by split_ifs; exacts [le_rfl, wt_nonneg v μ x])
  have e1 (x) : ∫ g, F x g ∂gaussianReal 0 1 = ((if M *ᵥ red x = w then
      wt v μ x * exp (-(1 / z - 1) * (∑ i, (x i - μ i) * d i / v i) ^ 2 / 2) else 0 : ℝ) : ℂ) := by
    rw [hF, integral_const_mul, mean_wave, ← Complex.ofReal_mul, hs, mul_pow, sq_sqrt k0, ite_mul, zero_mul, neg_mul]
  have e2 (g : ℝ) : ‖∑' x, F x g‖ = ‖waveSum M v μ (fun i => √(1 / z - 1) * g * (d i / v i) / (2 * π)) w‖ := by
    refine .trans (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] : _ =
      ‖Complex.exp ((√(1 / z - 1) * g * ∑ i, μ i * d i / v i : ℝ) * Complex.I) * ∑' x, F x g‖) ?_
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
  have hQ : 0 < (q : ℝ) ^ Fintype.card k := pow_pos one_Qr_pos _
  have mE : MeasurableSet {x : ℝ | g0 * √z < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have i1 : Integrable (fun g : ℝ => exp (-((1 / z - 1) * g ^ 2 / 2))) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
      rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]; positivity)
  have i2 : Integrable (fun g : ℝ => (1 + ε) * Set.indicator {x | g0 * √z < |x|} (1 : ℝ → ℝ) g) (gaussianReal 0 1) :=
    ((integrable_const 1).indicator mE).const_mul _
  have i3 := i1.add (integrable_const (ε * exp (ζ * g0 ^ 2 / (2 * (1 - ζ)))))
  have b := norm_integral_le_of_norm_le (μ := gaussianReal 0 1) (f := fun g => ((q : ℝ) ^ Fintype.card k : ℝ) • ∑' x, F x g)
    (i3.add i2) (ae_of_all _ fun g => by
      rw [norm_smul, norm_of_nonneg hQ.le, e2]
      exact (norm_waveSum_le M hv μ _ w).trans (dualSum_split M hv h0 h1 z0 z1 g00 hε hd g))
  rw [integral_smul, ← sum.tsum_eq, integral_add' i3 i2, integral_add' i1 (integrable_const _), mean_bell z0, integral_const,
    integral_const_mul, integral_indicator_one mE] at b
  simp only [e1, probReal_univ, one_smul] at b
  rw [← Complex.ofReal_tsum, norm_smul, norm_of_nonneg hQ.le, Complex.norm_real, add_assoc] at b
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hQ.le).trans b
end Shifted

variable {ρ : Row}
theorem inner_eq (I : Places ρ.m) (u v : Centre) : Row.inner I u v = ∑ i, join u i * join v i / join (lowered 0 I) i := by
  rw [Fintype.sum_sum_type, Row.inner, ← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp]
  simp only [join_inl, join_inr, lowered, sub_zero, one_mul, zero_mul]

theorem narrowing : Narrowing := by
  intro ρ κ F A G I v u w hv
  obtain ⟨⟨h0, h1, -⟩, ⟨e0, -⟩, ⟨z0, z1⟩, g00, -⟩ := F.smoothing
  have P := (F.above_zero I).positive F
  have hε : epsM (barA A) (fun i => dualVar (κ.ζ * join (lowered 0 I) i)) ≤ κ.ε := by
    convert G I using 2
    funext i
    rcases i with i | i <;> simp [join_inl, join_inr, lowered]
  have key := Shifted.narrowed_le (barA A) P.joined h0 h1 z0 z1 g00 hε (d := join v) (inner_eq I v v ▸ hv) (join u)
    fun c => w (finProdFinEquiv c)
  have r0 : 0 < √κ.ζ' := sqrt_pos.2 z0
  have k0 : 0 ≤ 1 / κ.ζ' - 1 := sub_nonneg.2 (one_le_one_div z0 z1.le)
  have nn (y : Pair) : 0 ≤ narrowed I κ.ζ' v (cast y - u) := by
    rw [narrowed, density_eq_bell]
    exact mul_nonneg (div_nonneg (bell_nonneg _ _) r0.le) (exp_pos _).le
  have le (y : Pair) : narrowed I κ.ζ' v (cast y - u) ≤ bell (lowered 0 I) (cast y - u) / √κ.ζ' := by
    rw [narrowed, density_eq_bell]
    refine mul_le_of_le_one_right (div_nonneg (bell_nonneg _ _) r0.le) (exp_le_one_iff.2 ?_)
    rw [neg_mul, neg_div, neg_nonpos]
    exact div_nonneg (mul_nonneg k0 (sq_nonneg _)) zero_le_two
  have c0 (y : Pair) : 0 ≤ if image A y = w then narrowed I κ.ζ' v (cast y - u) else 0 := by split_ifs; exacts [nn y, le_rfl]
  have s : Summable fun y : Pair => if image A y = w then narrowed I κ.ζ' v (cast y - u) else 0 :=
    ((P.summable u).div_const _).of_nonneg_of_le c0 fun y => by split_ifs; exacts [le y, (nn y).trans (le y)]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (?_ : ∑' y : Pair,
    (if image A y = w then narrowed I κ.ζ' v (cast y - u) else 0) ≤ _))
  · rw [ENNReal.ofReal_tsum_of_nonneg c0 s]
    exact tsum_congr fun y => by split_ifs <;> simp
  rw [card_rows, ← (join (S := ℤ)).tsum_eq] at key
  rw [le_div_iff₀ qpow_pos, mul_comm, Choice.narrow, one_add_div r0.ne', le_div_iff₀ r0, mul_assoc, ← tsum_mul_right]
  refine le_trans (le_of_eq (congrArg _ (tsum_congr fun y => ?_))) key
  by_cases c : image A y = w
  · rw [if_pos c, if_pos ((image_iff A y w).1 c), narrowed, density_eq_bell, bell_eq, inner_eq, mul_right_comm,
      div_mul_cancel₀ _ r0.ne']
    refine congrArg (fun s => _ * exp (-(1 / κ.ζ' - 1) * s ^ 2 / 2)) (sum_congr rfl fun i _ => ?_)
    rcases i with i | i <;> rfl
  · rw [if_neg c, if_neg fun g => c ((image_iff A y w).2 g), zero_mul]
end RimeCapped
