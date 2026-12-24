import Ml87.Glaze.Centred.Game.Proof.Heavy.Plan
import Ml87.Glaze.Centred.Game.Proof.Figures.HonestLack
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Scores` at the constants of ML-DSA-87.
/-! # The honest scores of a proposal -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open JointTest.Proof Prem Prem.Grid Qty.Honest

namespace Scores

theorem mean_keep {α : Type} (y : ℝ) (x : α) (g : Option α → ℝ≥0∞) :
    mean (keep y x) g = min (.ofReal (exp (-y))) 1 * g (some x) + (1 - min (.ofReal (exp (-y))) 1) * g none := by
  simp only [keep, mean_bind', mean_pure']
  rw [mean, tsum_bool, PMF.bernoulli_apply, PMF.bernoulli_apply, add_comm]
  simp [ENNReal.ofReal]

/-! ## A tilted score -/
/-- A normal distribution has the density `e^(-s θ)`, up to a factor, over the one with the mean moved by `s V`. -/
theorem lintegral_moved {V : ℝ} (hV : 0 < V) (m s : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f θ ∂gaussianReal m V.toNNReal =
      ∫⁻ θ, .ofReal (exp (s * m + s ^ 2 * V / 2 - s * θ)) * f θ ∂gaussianReal (m + s * V) V.toNNReal := by
  have v0 : V.toNNReal ≠ 0 := by simpa using hV
  rw [gaussianReal_of_var_ne_zero _ v0, gaussianReal_of_var_ne_zero _ v0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) (by fun_prop)]
  refine lintegral_congr fun θ => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 2
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hV.le]
  rw [mul_assoc _ (exp _), ← exp_add]
  congr 2
  field_simp; ring

/-- The ratio of the weight of a score to the weight of its proposal. -/
def ratioAt (s θ : ℝ) (n : ℤ) : ℝ≥0∞ := .ofReal (exp (-(|s| * 0.0012 - s * (n * unit - θ))))
theorem measurable_ratioAt (s : ℝ) (n : ℤ) : Measurable fun θ => ratioAt s θ n := by unfold ratioAt; fun_prop

theorem leaning_some (ρ : Row) (s : ℝ) (n : ℤ) : leaning ρ s (some n) =
    ∫⁻ θ, dithered θ n * min (ratioAt s θ n) 1 ∂gaussianReal ((s - 1 / 2) * ρ.B ^ 2) (ρ.B ^ 2).toNNReal := by
  have e (θ : ℝ) (b : Option ℤ) : (dithered θ >>= fun n => keep (|s| * 0.0012 - s * (n * unit - θ)) n) b =
      ∑' k, dithered θ k * (min (ratioAt s θ k) 1 * ind (some k = b) + (1 - min (ratioAt s θ k) 1) * ind (none = b)) := by
    rw [← mean_ind_eq, mean_bind']
    simp only [mean_keep]; rfl
  rw [leaning, mix_apply _ fun b => ?_]
  · refine lintegral_congr fun θ => ?_
    rw [e, tsum_eq_single n fun k hk => by simp [ind, hk]]
    simp [ind]
  · simp only [e]
    have := measurable_ratioAt s
    have := measurable_dithered
    exact Measurable.tsum fun k => by fun_prop

theorem weight_eq {ρ : Row} (hB : 0 < ρ.B) (s : ℝ) (n : ℤ) : freeMass ρ.B (chiLaw 257) n * weigh s n = leaningMass ρ s *
    ∫⁻ θ, dithered θ n * ratioAt s θ n ∂gaussianReal ((s - 1 / 2) * ρ.B ^ 2) (ρ.B ^ 2).toNNReal := by
  rw [freeMass_chi, lintegral_moved (by positivity) _ s (measurable_dithered n),
    show -ρ.B ^ 2 / 2 + s * ρ.B ^ 2 = (s - 1 / 2) * ρ.B ^ 2 by ring, leaningMass, weigh,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [mul_right_comm, mul_comm (dithered θ n), ← mul_assoc (ENNReal.ofReal _), ratioAt, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
  congr 3
  ring

theorem ratioAt_le {s : ℝ} (hs : |s| ≤ 100) : ∃ l : ℝ, |l| = 300000 ∧ ∀ θ n,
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

set_option exponentiation.threshold 300 in
/-- The dither rarely passes the margin. -/
theorem dither_tail {l : ℝ} (hl : |l| = 300000) (θ : ℝ) :
    ∑' n, dithered θ n * .ofReal (exp (l * (n * unit - θ) - 360)) ≤ 2⁻¹ ^ 215 := by
  have e (n : ℤ) : ENNReal.ofReal (exp (l * (n * unit - θ) - 360)) = weigh l n * .ofReal (exp (-(l * θ) - 360)) := by
    rw [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
  simp only [e, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (mgf_of_le r2_le (fun n => (dithered_within θ n).1) l) _).trans ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, factor_eq, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((exp_le_exp.2 ?_).trans (exp_neg_le 160)) (by positivity)).trans (by norm_num))
  have u := pow_le_pow_left₀ unit_mem.1.le unit_mem.2 2
  have l1 := neg_abs_le l
  rw [← sq_abs l, hl, r2, s2]
  rw [hl] at l1
  norm_num at u ⊢
  linarith

/-! ## A radius beyond the ends -/
theorem chi_beyond : chiLaw 257 (Set.Ico (endAt 0) (endAt 63))ᶜ = 2⁻¹ ^ 77 := by
  have := chi_nullSingleton 257
  have a := (sum_piece (k := 63) le_rfl).1
  have e : (Set.Ico (endAt 0) (endAt 63))ᶜ = Set.Iio (endAt 0) ∪ Set.Ici (endAt 63) := by
    ext r; simp only [Set.mem_compl_iff, Set.mem_Ico, not_and_or, not_le, not_lt, Set.mem_union, Set.mem_Iio, Set.mem_Ici]
  rw [e, measure_union (Set.Iio_disjoint_Ici a) measurableSet_Ici, measure_congr Iio_ae_eq_Iic, chi_low, chi_high,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by positivity)]
  norm_num

theorem freeScore_given (ρ : Row) (x : ℤ × Bool) :
    2⁻¹ ^ 77 * freeScore ρ (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] x = ind (x.2 = true) * freeScore ρ (chiLaw 257) x := by
  have : IsProbabilityMeasure (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] := cond_isProbabilityMeasure (by rw [chi_beyond]; simp)
  obtain ⟨n, b⟩ := x
  rw [freeScore_apply, freeScore_apply, ProbabilityTheory.cond, chi_beyond, Measure.restrict_smul, freeMass, Measure.prod_smul_left,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  cases b
  · rw [radii_false, Measure.restrict_restrict measurableSet_Ico]
    simp
  · rw [radii_true, Measure.restrict_restrict measurableSet_Ico.compl, Set.inter_self, ind_pos rfl, one_mul, freeMass]

theorem mean_each_given {α : Type} {h : ℕ} {p q : PMF α} {c : ℝ≥0∞} {w : α → ℝ≥0∞} (e : ∀ x, c * q x = w x * p x) (i : Fin h)
    (g : (Fin h → α) → ℝ≥0∞) :
    c * mean (each h fun j => if j = i then q else p) g = mean (each h fun _ => p) fun n => w (n i) * g n := by
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [each_apply, each_apply, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), if_pos rfl,
    prod_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj)], ← mul_assoc, ← mul_assoc, e]
  ring

theorem sum_first {h : ℕ} (E : Fin h → Prop) : ∑ i, ind (E i ∧ ∀ j < i, ¬ E j) = ind (∃ i, E i) := by
  by_cases a : ∃ i, E i
  · obtain ⟨i, hi, least⟩ := wellFounded_lt.has_min {i | E i} a
    rw [ind_pos a, sum_eq_single i, ind_pos ⟨hi, fun j hj b => least j b hj⟩]
    · refine fun k _ hk => ind_neg fun b => ?_
      rcases lt_or_gt_of_ne hk with c | c
      exacts [least k b.1 c, b.2 i c hi]
    · simp
  · rw [ind_neg a]
    exact sum_eq_zero fun i _ => ind_neg fun b => a ⟨i, b.1⟩

theorem outside_some (ρ : Row) (h : ℕ) (v : ℤ) : (h + 1 : ℕ) * 2⁻¹ ^ 77 * outside ρ (h + 1) (some v) = beyond ρ (h + 1) v := by
  rw [← mean_ind_eq, outside, Nat.add_sub_cancel, interval]
  simp only [mean_bind', mean_map', mean_pure', zero_add]
  rw [mean_unif, Fintype.card_fin, mul_right_comm, ENNReal.mul_div_cancel (by simp) (by simp), mul_comm, mul_sum, beyond,
    ← mean_ind_eq, freeSum, mean_map]
  simp only [Nat.cast_inj, Fin.val_inj, Nat.cast_lt, Fin.val_fin_lt, apply_ite (freeScore ρ)]
  rw [sum_congr rfl fun i _ => mean_each_given (freeScore_given ρ) i _, ← mean_sum]
  refine congrArg _ (funext fun n => ?_)
  rw [Prod.mk.injEq, ind_and, decide_eq_true_eq, ← sum_first, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← ind_and, ← ind_and]
  refine ind_congr ?_
  split_ifs with a <;> simp_all [and_comm]

end Scores
open Scores

theorem leans : Leans := by
  intro ρ hρ s hs
  have hB : 0 < ρ.B := lt_of_lt_of_le (by norm_num) (rowFacts hρ).B.1
  obtain ⟨l, hl, split⟩ := ratioAt_le hs
  have := measurable_ratioAt s
  have := measurable_dithered
  simp only [Under, weight_eq hB, leaning_some]
  refine ⟨fun n => mul_le_mul_right (lintegral_mono fun θ => mul_le_mul_right (min_le_left ..) _) _, ?_⟩
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun n => lintegral_mono fun θ => (mul_le_mul_right (split θ n) _).trans_eq
    (mul_add ..)).trans ?_) _
  rw [tsum_congr fun n => lintegral_add_left (by fun_prop) _, ENNReal.tsum_add, ← lintegral_tsum (f := fun (n : ℤ) θ =>
    dithered θ n * .ofReal (exp (l * (n * unit - θ) - 360))) fun n => Measurable.aemeasurable (by fun_prop)]
  exact add_le_add le_rfl ((lintegral_mono (dither_tail hl)).trans_eq (by simp))

theorem outsides : Outside := by
  intro ρ h h1
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact ⟨fun v => (outside_some ρ h v).le, by simp only [← outside_some, ENNReal.tsum_mul_left, add_zero, le_refl]⟩

end Glaze.Game.Heavy
