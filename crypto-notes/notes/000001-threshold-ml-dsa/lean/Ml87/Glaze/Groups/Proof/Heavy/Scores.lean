import Ml87.Glaze.Groups.Statement.Heavy
import Ml87.Glaze.Centred.Game.Proof.Heavy.Scores
import Ml87.Glaze.Groups.Proof.Ripple.Sums
import Ml87.Glaze.Groups.Proof.Ripple.Lines
-- A copy of `Ml87.Glaze.Joined.Proof.Heavy.Scores` for keys on small groups.
/-! # The honest scores of a proposal -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open JointTest.Proof Qty.Honest
open Game.Heavy (keep Under)
open Game.Heavy.Scores (mean_keep ratioAt measurable_ratioAt dither_tail chi_beyond mean_each_given sum_first)
variable {L : Line}

theorem pi_density {ι X : Type} [Fintype ι] [MeasurableSpace X] (μ ν : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (e : ∀ i, μ i = (ν i).withDensity (f i)) :
    Measure.pi μ = (Measure.pi ν).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [fun i => show μ i (s i) = ∫⁻ a, (s i).indicator (f i) a ∂ν i by rw [e, withDensity_apply _ (hs i), lintegral_indicator (hs i)]]
  rw [← Pingo.Scores.Proof.lintegral_pi_prod ν fun i => (hf i).indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
/-- The standard normal distribution over one with a moved mean and another variance. -/
theorem normal_moved {τ : ℝ} (h : 0 < τ) (a : ℝ) : gaussianReal 0 1 =
    (gaussianReal (-a / τ) τ⁻¹.toNNReal).withDensity fun y => .ofReal (exp (-log τ / 2 + a ^ 2 / (2 * τ) + a * y + (τ - 1) * y ^ 2 / 2)) := by
  have v0 : τ⁻¹.toNNReal ≠ 0 := by simpa using h
  rw [gaussianReal_of_var_ne_zero _ v0, gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF ..) (by fun_prop)]
  refine congrArg _ (funext fun y => ?_)
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp only [gaussianPDFReal, Real.coe_toNNReal _ (inv_pos.2 h).le, NNReal.coe_one]
  have r : exp (-log τ / 2) = √τ⁻¹ := by rw [sqrt_eq_rpow, rpow_def_of_pos (inv_pos.2 h), log_inv]; congr 1; ring
  have p : 0 < √τ⁻¹ := sqrt_pos.2 (inv_pos.2 h)
  rw [add_assoc, add_assoc, exp_add (-log τ / 2), r, sqrt_mul (by positivity) τ⁻¹, mul_inv, mul_mul_mul_comm, mul_assoc _ _⁻¹, inv_mul_cancel₀ p.ne', ← exp_add, mul_one, mul_one, mul_one]
  congr 2
  have := h.ne'
  rw [← div_eq_mul_inv 2 τ]
  field_simp; ring
/-- The score at a normal latent. -/
def at' (L : Line) (g : Fin 257 → ℝ) : ℝ := L.Ct - L.B * g 0 - L.t * (∑ i, g i ^ 2) / 2
theorem measurable_at : Measurable (at' L) := by unfold at'; fun_prop
theorem free_pi (n : ℤ) : Rip.freeMass L (chiLaw 257) n = ∫⁻ g, dithered (at' L g) n ∂Measure.pi fun _ => gaussianReal 0 1 := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have := sphereLaw_prob (n := 257) (by norm_num)
  have m : Measurable fun g : Vec 257 => dithered (L.Ct - L.B * g 0 - L.t * ‖g‖ ^ 2 / 2) n := (Prem.measurable_dither n).comp (by fun_prop)
  have e := lintegral_map (μ := (chiLaw 257).prod (sphereLaw 257)) m (by fun_prop : Measurable fun p : ℝ × Vec 257 => p.1 • p.2)
  rw [show Measure.map _ _ = _ from Prem.spherical_chi, ← map_pi_eq_stdGaussian, lintegral_map m (PiLp.continuous_toLp 2 _).measurable] at e
  refine .trans (lintegral_congr_ae ?_) (e.symm.trans (lintegral_congr fun g => by rw [EuclideanSpace.real_norm_sq_eq]; rfl))
  have one : ∀ᵐ u ∂sphereLaw 257, ‖u‖ = 1 := by
    refine Measure.ae_smul_measure ((ae_map_iff measurable_subtype_coe.aemeasurable ?_).2 (.of_forall fun u => by simpa using u.2)) _
    exact (measurableSet_singleton (1 : ℝ)).preimage measurable_norm
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := chiLaw 257)).ae one] with p hp
  rw [norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul]
  congr 2; ring
/-- The distribution of the latent in the proposal. -/
abbrev moved (L : Line) (s : ℝ) : Measure (Fin 257 → ℝ) :=
  Measure.pi fun i : Fin 257 => gaussianReal (if i = 0 then -s * L.B / (1 + s * L.t) else 0) (1 + s * L.t)⁻¹.toNNReal
theorem weight_eq {s : ℝ} (h : 0 < 1 + s * L.t) (n : ℤ) : Rip.freeMass L (chiLaw 257) n * weigh s n =
    leaningMass L s * ∫⁻ g, dithered (at' L g) n * ratioAt s (at' L g) n ∂moved L s := by
  let a (i : Fin 257) : ℝ := if i = 0 then s * L.B else 0
  have m : Measurable fun g => dithered (at' L g) n := (Prem.measurable_dither n).comp measurable_at
  rw [free_pi, pi_density _ (fun i : Fin 257 => gaussianReal (if i = 0 then -s * L.B / (1 + s * L.t) else 0) (1 + s * L.t)⁻¹.toNNReal)
    (f := fun i y => .ofReal (exp (-log (1 + s * L.t) / 2 + a i ^ 2 / (2 * (1 + s * L.t)) + a i * y + (1 + s * L.t - 1) * y ^ 2 / 2))) (fun i => by fun_prop)
    (fun i => (normal_moved h (a i)).trans (by by_cases e : i = 0 <;> simp [a, e])),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) m, leaningMass, weigh,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun g => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, mul_right_comm, mul_comm (dithered _ n), ← mul_assoc (ENNReal.ofReal _), ratioAt,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
  congr 3
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, card_univ, Fintype.card_fin, a, ite_pow, ite_mul, sum_ite_eq', mem_univ, if_true, at', nsmul_eq_mul,
    zero_mul, zero_pow two_ne_zero]
  push_cast; ring
theorem leaning_some (s : ℝ) (n : ℤ) : leaning L s (some n) = ∫⁻ g, dithered (at' L g) n * min (ratioAt s (at' L g) n) 1 ∂moved L s := by
  have e (θ : ℝ) (b : Option ℤ) : (dithered θ >>= fun n => keep (|s| * 0.0012 - s * (n * unit - θ)) n) b =
      ∑' k, dithered θ k * (min (ratioAt s θ k) 1 * ind (some k = b) + (1 - min (ratioAt s θ k) 1) * ind (none = b)) := by
    rw [← mean_ind_eq, mean_bind']
    simp only [mean_keep]; rfl
  rw [leaning, mix_apply _ fun b => ?_]
  · refine lintegral_congr fun g => (e (at' L g) _).trans ?_
    rw [tsum_eq_single n fun k hk => by simp [ind, hk]]
    simp [ind]
  · have m : Measurable fun θ : ℝ => (dithered θ >>= fun n => keep (|s| * 0.0012 - s * (n * unit - θ)) n) b := by
      simp only [e]
      have := measurable_ratioAt s
      have := Prem.measurable_dither
      exact Measurable.tsum fun k => by fun_prop
    exact m.comp measurable_at
theorem ratioAt_le {s : ℝ} (hs : |s| ≤ 110) : ∃ l : ℝ, |l| = 300000 ∧ ∀ θ n,
    ratioAt s θ n ≤ min (ratioAt s θ n) 1 + .ofReal (exp (l * (n * unit - θ) - 360)) := by
  have key : ∃ l : ℝ, |l| = 300000 ∧ ∀ x, 0 ≤ -(|s| * 0.0012 - s * x) → s ≠ 0 → -(|s| * 0.0012 - s * x) ≤ l * x - 360 := by
    rcases le_total 0 s with a | a
    · rw [abs_of_nonneg a] at hs ⊢
      refine ⟨300000, by norm_num, fun x h s0 => ?_⟩
      have : 0 ≤ x - 0.0012 := nonneg_of_mul_nonneg_right (a := s) (by linarith) (a.lt_of_ne' s0)
      nlinarith
    · rw [abs_of_nonpos a] at hs ⊢
      refine ⟨-300000, by norm_num, fun x h s0 => ?_⟩
      have : 0 ≤ -x - 0.0012 := nonneg_of_mul_nonneg_right (a := -s) (by linarith) (neg_pos.2 (a.lt_of_ne s0))
      nlinarith
  obtain ⟨l, hl, h⟩ := key
  refine ⟨l, hl, fun θ n => ?_⟩
  by_cases c : -(|s| * 0.0012 - s * (n * unit - θ)) ≤ 0
  · exact le_add_right (le_min le_rfl (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 c)))
  · exact le_add_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (h _ (not_le.1 c).le fun s0 => c (by simp [s0]))))
theorem leans (hL : L ∈ lines) {s : ℝ} (hs : |s| ≤ 110) :
    Under (leaning L s) (leaningMass L s) (fun n => Rip.freeMass L (chiLaw 257) n * weigh s n) (2⁻¹ ^ 215) := by
  have τ : 0 < 1 + s * L.t := by have := (Rip.lineFacts hL).t; have := (abs_le.1 hs).1; nlinarith
  obtain ⟨l, hl, split⟩ := ratioAt_le hs
  have a (n) : Measurable fun g => ratioAt s (at' L g) n := (measurable_ratioAt s n).comp measurable_at
  have b (n) : Measurable fun g => dithered (at' L g) n := (Prem.measurable_dither n).comp measurable_at
  have c := measurable_at (L := L)
  simp only [Under, weight_eq τ, leaning_some]
  refine ⟨fun n => mul_le_mul_right (lintegral_mono fun θ => mul_le_mul_right (min_le_left ..) _) _, ?_⟩
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun n => lintegral_mono fun θ => (mul_le_mul_right (split _ n) _).trans_eq
    (mul_add ..)).trans ?_) _
  rw [tsum_congr fun n => lintegral_add_left (f := fun g => dithered (at' L g) n * min (ratioAt s (at' L g) n) 1) ((b n).mul ((a n).min measurable_const)) _, ENNReal.tsum_add, ← lintegral_tsum (f := fun (n : ℤ) g =>
    dithered (at' L g) n * .ofReal (exp (l * (n * unit - at' L g) - 360))) fun n => Measurable.aemeasurable (by have := b n; fun_prop)]
  exact add_le_add le_rfl ((lintegral_mono fun g => dither_tail hl _).trans_eq (by simp))

/-! ## A radius beyond the ends -/
theorem freeScore_given (x : ℤ × Bool) :
    2⁻¹ ^ 77 * freeScore L (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] x = ind (x.2 = true) * freeScore L (chiLaw 257) x := by
  have : IsProbabilityMeasure (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] := cond_isProbabilityMeasure (by rw [chi_beyond]; simp)
  have := chiLaw_prob (n := 257) (by norm_num)
  obtain ⟨n, b⟩ := x
  rw [Rip.freeScore_apply, Rip.freeScore_apply, ProbabilityTheory.cond, chi_beyond, Measure.restrict_smul, Rip.freeMass, Measure.prod_smul_left,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  cases b
  · rw [Prem.radii_false, Measure.restrict_restrict measurableSet_Ico]
    simp
  · rw [Prem.radii_true, Measure.restrict_restrict measurableSet_Ico.compl, Set.inter_self, ind_pos rfl, one_mul, Rip.freeMass]
theorem outside_some (h : ℕ) (v : ℤ) : (h + 1 : ℕ) * 2⁻¹ ^ 77 * outside L (h + 1) (some v) = beyond L (h + 1) v := by
  rw [← mean_ind_eq, outside, Nat.add_sub_cancel, interval]
  simp only [mean_bind', mean_map', mean_pure', zero_add]
  rw [mean_unif, Fintype.card_fin, mul_right_comm, ENNReal.mul_div_cancel (by simp) (by simp), mul_comm, mul_sum, beyond,
    ← mean_ind_eq, freeSum, mean_map]
  simp only [Nat.cast_inj, Fin.val_inj, Nat.cast_lt, Fin.val_fin_lt, apply_ite (freeScore L)]
  rw [sum_congr rfl fun i _ => mean_each_given freeScore_given i _, ← mean_sum]
  refine congrArg _ (funext fun n => ?_)
  rw [Prod.mk.injEq, ind_and, decide_eq_true_eq, ← sum_first, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← ind_and, ← ind_and]
  refine ind_congr ?_
  split_ifs with a <;> simp_all [and_comm]
theorem outsides {h : ℕ} (h1 : 1 ≤ h) : Under (outside L h) (h * 2⁻¹ ^ 77) (beyond L h) 0 := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact ⟨fun v => (outside_some h v).le, by simp only [← outside_some, ENNReal.tsum_mul_left, add_zero, le_refl]⟩

end Glaze.Game.Joined.Heavy
