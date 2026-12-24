import Glaze.Game.Proof.Premises.Shells
import Glaze.Game.Proof.Premises.Grid
import Glaze.Game.Proof.Premises.Sums
import Glaze.Game.Proof.Premises.Marginal
/-! # No shell is much likelier given the opened sum

At a fixed radius the density `c (1 - u²)¹²⁷` of one coordinate lies below a multiple of a normal density, which is wide enough for the
comb. -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

namespace Extra

/-- The mass of a score at the radius `r`. -/
def atRadius (B r : ℝ) (n : ℤ) : ℝ≥0∞ := ∫⁻ u, dithered (-(r * B * u 0) - B ^ 2 / 2) n ∂sphereLaw 257

theorem measurable_joint (B : ℝ) (n : ℤ) : Measurable fun p : ℝ × Vec 257 => dithered (-(p.1 * B * p.2 0) - B ^ 2 / 2) n :=
  (measurable_dithered n).comp (by fun_prop)
theorem measurable_atRadius (B : ℝ) (n : ℤ) : Measurable fun r => atRadius B r n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  exact (measurable_joint B n).lintegral_prod_right'
theorem freeMass_eq (B : ℝ) (ν : Measure ℝ) (n : ℤ) : freeMass B ν n = ∫⁻ r, atRadius B r n ∂ν := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  exact lintegral_prod _ (measurable_joint B n).aemeasurable

/-- One coordinate of a uniform direction lies below `1.36` times the normal distribution of variance `1/254`. -/
theorem sphere_le {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ u, ψ (u 0) ∂sphereLaw 257 ≤ .ofReal 1.36 * ∫⁻ t, ψ t ∂gaussianReal 0 (1 / 254 : ℝ).toNNReal := by
  obtain ⟨c, c0, c1, h⟩ := marginal
  rw [h ψ hψ, gaussianReal_of_var_ne_zero _ (by simp), lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) hψ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [Pi.mul_apply, ← mul_assoc, gaussianPDF, ← ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : (1 - t ^ 2) ^ 127 ≤ exp (-t ^ 2) ^ 127 :=
    pow_le_pow_left₀ (by nlinarith [ht.1, ht.2]) (by linarith [Real.add_one_le_exp (-t ^ 2)]) _
  have h2 : √(2 * π * (1 / 254)) ≤ 0.16 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have h3 : (0.16 : ℝ)⁻¹ ≤ (√(2 * π * (1 / 254)))⁻¹ := inv_anti₀ (by positivity) h2
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by norm_num), show -(t - 0) ^ 2 / (2 * (1 / 254)) = (127 : ℕ) * -t ^ 2 by push_cast; ring,
    Real.exp_nat_mul, ← mul_assoc]
  refine mul_le_mul (c1.trans ?_) h1 (pow_nonneg (by nlinarith [ht.1, ht.2]) _) (by positivity)
  norm_num at h3 ⊢; linarith

theorem atRadius_le (B r : ℝ) (n : ℤ) : atRadius B r n ≤ .ofReal 1.36 * ∫⁻ t, dithered (((r * B) ^ 2 / 254 / 2 - B ^ 2 / 2) + t) n
    ∂gaussianReal (-((r * B) ^ 2 / 254) / 2) ((r * B) ^ 2 / 254).toNNReal := by
  have e : gaussianReal (-((r * B) ^ 2 / 254) / 2) ((r * B) ^ 2 / 254).toNNReal =
      ((gaussianReal 0 (1 / 254 : ℝ).toNNReal).map (-(r * B) * ·)).map (· + -((r * B) ^ 2 / 254) / 2) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, Real.coe_toNNReal _ (by norm_num), NNReal.coe_mk]; ring
  have m := measurable_dithered n
  rw [e, Measure.map_map (by fun_prop) (by fun_prop),
    lintegral_map (f := fun t => dithered (((r * B) ^ 2 / 254 / 2 - B ^ 2 / 2) + t) n) (m.comp (by fun_prop)) (by fun_prop)]
  refine (sphere_le (ψ := fun t => dithered (-(r * B * t) - B ^ 2 / 2) n) (m.comp (by fun_prop))).trans_eq ?_
  congr 1
  exact lintegral_congr fun t => congrArg (dithered · n) (by simp only [Function.comp]; ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sumMass_update (F Y : ℤ → ℝ≥0∞) (i : ι) (v : ℤ) :
    sumMass (Function.update (fun _ : ι => F) i Y) v = ∑' n, sumMass (fun _ : {j // j ≠ i} => F) n * Y (v - n) := by
  rw [sumMass_erase _ i, Function.update_self, funext fun j : {j // j ≠ i} => Function.update_of_ne j.2 Y fun _ : ι => F]

/-- The terms are linear in one score. -/
theorem terms_lintegral (F : ℤ → ℝ≥0∞) (i : ι) (ν : Measure ℝ) {Y : ℝ → ℤ → ℝ≥0∞} (hY : ∀ n, Measurable fun r => Y r n) (v : ℤ) :
    terms Set.univ (sumMass (Function.update (fun _ : ι => F) i fun n => ∫⁻ r, Y r n ∂ν)) v =
      ∫⁻ r, terms Set.univ (sumMass (Function.update (fun _ : ι => F) i (Y r))) v ∂ν := by
  have m1 : ∀ (c : ℤ → ℝ≥0∞) w, Measurable fun r => ∑' n, c n * Y r (w - n) := fun c w =>
    Measurable.tsum fun n => (hY _).const_mul _
  simp only [terms, sumMass_update]
  rw [lintegral_tsum fun K => (Finset.measurable_sum _ fun J _ => (m1 _ _).const_mul _).aemeasurable]
  refine tsum_congr fun K => ?_
  rw [lintegral_finset_sum _ fun J _ => (m1 _ _).const_mul _]
  refine sum_congr rfl fun J _ => ?_
  rw [lintegral_const_mul _ (m1 _ _), lintegral_tsum fun n => ((hY _).const_mul _).aemeasurable]
  simp only [lintegral_const_mul _ (hY _)]

theorem endAt_mono {s t : ℕ} (h : s ≤ t) (ht : t ≤ 63) : endAt s ≤ endAt t := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t _ ih => exact (ih (by omega)).trans (endAt_lt (by omega)).le

theorem extra_mem : ∀ᵐ r ∂extra, 8 ≤ r ∧ r ≤ 25 := by
  have h : ∀ s < 63, ∀ᵐ r ∂(chiLaw 257).restrict (Set.Ico (endAt s) (endAt (s + 1))), 8 ≤ r ∧ r ≤ 25 := fun s hs =>
    (ae_restrict_mem measurableSet_Ico).mono fun r hr => ⟨(ends_mem.1.trans (endAt_mono s.zero_le hs.le)).trans hr.1,
      (hr.2.le.trans (endAt_mono hs le_rfl)).trans ends_mem.2⟩
  rw [extra, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (h 0 (by norm_num)) _, Measure.ae_smul_measure (h 62 (by norm_num)) _⟩

theorem factor_le {N : ℕ} (h : N ≤ 128) : (1 * (1 + 2⁻¹ ^ 200) ^ 2 : ℝ≥0∞) ^ N ≤ .ofReal 1.1 := by
  rw [one_mul, Grid.factor_eq, ← pow_mul, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + 2⁻¹ ^ 200 : ℝ) ^ (2 * N) ≤ (1 + 2⁻¹ ^ 12) ^ 256 :=
        (pow_le_pow_left₀ (by positivity) (by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ exp (2⁻¹ ^ 12) ^ 256 := by gcongr; linarith [Real.add_one_le_exp (2⁻¹ ^ 12)]
    _ ≤ 1.1 := by
      rw [← Real.exp_nat_mul]
      exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

/-- The bound at one radius. -/
theorem terms_atRadius (h : Fintype.card ι ≤ 128) {B r : ℝ} (hB : 0.088 ≤ B ∧ B ≤ 0.158) (hr : 8 ≤ r ∧ r ≤ 25) (i : ι) (v : ℤ) :
    terms Set.univ (sumMass (Function.update (fun _ : ι => freeMass B (chiLaw 257)) i (atRadius B r))) v ≤
      .ofReal (2.45 * (unit * exp (-(v * unit)))) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨hu, hu'⟩ := Grid.unit_mem
  have a0 : 0.704 ≤ r * B := by nlinarith
  have a1 : r * B ≤ 3.95 := by nlinarith
  set θ : ι → ℝ := Function.update 0 i ((r * B) ^ 2 / 254 / 2 - B ^ 2 / 2) with hθ
  set D : ι → ℝ := Function.update (fun _ => B ^ 2) i ((r * B) ^ 2 / 254) with hD
  obtain ⟨e, he, w, -⟩ := comb_sum θ D (fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hD, Function.update_self]; nlinarith
    · rw [hD, Function.update_of_ne hj]; nlinarith) (fun j n => Within.refl _) v
  have up := terms_le (I := Set.univ) (sumMass_le (c := Function.update 1 i (.ofReal 1.36))
    (f := Function.update (fun _ : ι => freeMass B (chiLaw 257)) i (atRadius B r))
    (g := fun j n => ∫⁻ t, dithered (θ j + t) n ∂gaussianReal (-D j / 2) (D j).toNNReal) fun j n => by
      rcases eq_or_ne j i with rfl | hj
      · simpa only [hθ, hD, Function.update_self] using atRadius_le B r n
      · simp only [hθ, hD, Function.update_of_ne hj, Pi.one_apply, Pi.zero_apply, one_mul, zero_add, freeMass_chi, le_refl]) v
  rw [prod_update_of_mem (mem_univ i)] at up
  simp only [Pi.one_apply, prod_const_one, mul_one] at up
  refine up.trans ((mul_le_mul_right (w.trans (mul_le_mul_left (factor_le h) _)) _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have l0 := Glaze.Proof.level_pos combTable (by norm_num)
  have l1 : level combTable ≤ 1 := by linarith [(abs_le.1 combFigures'.2.2.1).2]
  have e1 : |e| ≤ 1 / 4 := he.trans <| (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-40.5 : ℝ) ≤ -2 by norm_num)).trans_eq <| by
    rw [Real.rpow_neg two_pos.le]; norm_num
  have x1 : exp (∑ j, θ j + Fintype.card ι * unit ^ 2 / 24) ≤ 1.25 := by
    have c1 : (Fintype.card ι : ℝ) ≤ 128 := by exact_mod_cast h
    have u2 : unit ^ 2 ≤ 1 / 1000 := (pow_le_pow_left₀ hu.le hu' 2).trans (by norm_num)
    have : (Fintype.card ι : ℝ) * unit ^ 2 ≤ 128 * (1 / 1000) := mul_le_mul c1 u2 (by positivity) (by norm_num)
    refine (exp_le_exp.2 (show _ ≤ 0.2 from ?_)).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    rw [hθ, sum_update_of_mem (mem_univ i)]
    simp only [Pi.zero_apply, sum_const_zero, add_zero]
    nlinarith
  rw [sub_eq_add_neg, exp_add]
  have p := mul_pos hu (exp_pos (-(v * unit)))
  have q : level combTable * exp (∑ j, θ j + Fintype.card ι * unit ^ 2 / 24) * (1 + e) ≤ 1 * 1.25 * (1 + 1 / 4) :=
    mul_le_mul (mul_le_mul l1 x1 (exp_pos _).le zero_le_one) (by linarith [le_abs_self e]) (by linarith [neg_abs_le e]) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left q p.le]

end Extra
open Extra

/-- With one radius on the excess of the outer shells and the others uncut, the sum with `E_∞` has at most `2.45 · 2⁻⁷⁷` times the
exponential masses. -/
theorem extra_terms {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι ≤ 128) {B : ℝ} (hB : 0.088 ≤ B ∧ B ≤ 0.158) (i : ι)
    (v : ℤ) : terms Set.univ (sumMass (Function.update (fun _ : ι => freeMass B (chiLaw 257)) i (freeMass B extra))) v ≤
      .ofReal (2.45 * 2⁻¹ ^ 77 * (unit * exp (-(v * unit)))) := by
  rw [funext (freeMass_eq B extra), terms_lintegral _ _ _ (measurable_atRadius B)]
  refine (lintegral_mono_ae (extra_mem.mono fun r hr => terms_atRadius h hB hr i v)).trans_eq ?_
  rw [lintegral_const, extra_univ, mul_right_comm, ENNReal.ofReal_mul' (q := 2⁻¹ ^ 77) (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Prem
