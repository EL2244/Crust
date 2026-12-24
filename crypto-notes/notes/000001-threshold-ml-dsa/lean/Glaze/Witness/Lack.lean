import Glaze.Proof.MeanLack
import Glaze.Proof.LackConvex
import Glaze.Witness.Attempt
import Glaze.Witness.Haar

/-! # Glaze: the premises on the lack can be met, and the lack is needed

`MeanLack` takes the convexity of `δ` as a premise. It holds at the deviations of the rows of `proofs/glaze.md` for each table with the bound on the ripple
given there, and for every table at a wide deviation. -/
noncomputable section
namespace Glaze.Witness
open MeasureTheory ProbabilityTheory Real Set Glaze.Proof
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ} {table : Fin N → ℝ}

/-- With a ripple of at most `2^{-40.5}` at `D₀ = 0.016`, `δ` is convex at every level and every deviation from `0.032` on,
which covers the rows of `proofs/glaze.md`. -/
theorem convex_on_rows (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2)
    (hr : ripple table 0.016 ≤ (2 : ℝ) ^ (-40.5 : ℝ)) {s : ℝ} (hs : 0.032 ≤ s) (Λ : ℝ) :
    ConvexOn ℝ univ (lackLow N table s Λ) := by
  refine lackConvex N table s Λ 0.016 hN ht (by norm_num) (by linarith) ?_
  have a : (2 : ℝ) ^ (-40.5 : ℝ) ≤ 1 / 64 := by
    refine (rpow_le_rpow_of_exponent_le one_le_two (show (-40.5 : ℝ) ≤ ((-6 : ℤ) : ℝ) by norm_num)).trans ?_
    rw [rpow_intCast]; norm_num
  have b : (1 : ℝ) / 40 ≤ √(s ^ 2 - 0.016 ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have c : 1 / √(s ^ 2 - 0.016 ^ 2) ≤ 40 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have := mul_le_mul (hr.trans a) (add_le_add_right c 1) (by positivity) (by norm_num)
  linarith

/-- At the deviation two, `δ` is convex for every table. -/
theorem convex_wide (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (Λ : ℝ) :
    ConvexOn ℝ univ (lackLow N table 2 Λ) := by
  refine lackConvex N table 2 Λ 1 hN ht one_pos one_lt_two ?_
  have b : (1 : ℝ) ≤ √(2 ^ 2 - 1 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have c : 1 / √((2 : ℝ) ^ 2 - 1 ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have := mul_le_mul (ripple_met table hN) (add_le_add_right c 1) (by positivity) (by norm_num)
  linarith

/-- **The premises of `MeanLack` hold together**: a table of 128 entries, deviation two, a Haar rotation of `ℝ^{257}`, two
shifted indices of length 32, and seven cheaters with `B = 0.1` and weights at `1 + 5/2¹²`. -/
theorem meanLack_premises : ∃ (table : Fin 128 → ℝ) (lo hi : ZMod 32 × ZMod 32 → ℝ) (dir key : Fin 7 → Vec (256 + 1))
    (β : Fin 7 → ℝ), (∀ J, 0 ≤ table J ∧ table J < log 2) ∧ Function.Injective table ∧
    ConvexOn ℝ univ (lackLow 128 table 2 2.41) ∧
    Haar (haarRot (256 + 1)) (fun t => Unitary.linearIsometryEquiv t) ∧
    (Measurable fun p : Rot (256 + 1) × Vec (256 + 1) => Unitary.linearIsometryEquiv p.1 p.2) ∧
    (∀ j, 0 ≤ lo j ∧ lo j < hi j) ∧ (∀ i, ‖dir i‖ = 1 ∧ ‖key i‖ = 1 / 10) ∧ ∀ i, 0 < β i ∧ β i ≤ 1 + 5 / 4096 := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have ht : ∀ J : Fin 128, 0 ≤ (J : ℕ) / 128 * log 2 ∧ (J : ℕ) / 128 * log 2 < log 2 := fun J => by
    have : ((J : ℕ) : ℝ) < 128 := by exact_mod_cast J.2
    exact ⟨by positivity, mul_lt_of_lt_one_left h2 (by linarith)⟩
  refine ⟨fun J => (J : ℕ) / 128 * log 2, fun _ => 15, fun _ => 17, fun _ => EuclideanSpace.single 0 1,
    fun _ => EuclideanSpace.single 0 (1 / 10), fun _ => 1 + 5 / 4096, ht, fun J J' h => ?_,
    convex_wide (by norm_num) ht _, (haar_exists _).2.1,
    (haar_exists _).2.2, fun _ => by norm_num, fun _ => by simp, fun _ => by norm_num⟩
  have := mul_right_cancel₀ h2.ne' h
  have : ((J : ℕ) : ℝ) = (J' : ℕ) := by linarith
  exact Fin.ext (by exact_mod_cast this)

/-- **Control: the lack is needed.** For a chain of 13 bits, a table of one entry and no spread of the scores, `E_∞` has
mass on `[-1, 0)`, where the true terms have none. -/
theorem lack_needed : ¬ (Measure.conv (tableLaw 1 fun _ => 0) (dither 0)).restrict (Ico (0 - 1) (0 + 1 - 1)) ≤
    Measure.conv (tablePart 1 (fun _ => 0) (Ico 0 (13 : ℕ))) (dither 0) := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have hd : dither 0 = Measure.dirac 0 := by simp [dither]
  have hI : Measurable ((Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iio
  have hI' : Measurable ((Iio (0 : ℝ) ∩ Ico (0 - 1) (0 + 1 - 1)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_Iio.inter measurableSet_Ico)
  rw [hd, Measure.conv_dirac_zero, Measure.conv_dirac_zero]
  intro h
  have h := h (Iio 0)
  rw [Measure.restrict_apply measurableSet_Iio, ← lintegral_indicator_one measurableSet_Iio,
    ← lintegral_indicator_one (measurableSet_Iio.inter measurableSet_Ico), lintegral_tableLaw _ hI',
    lintegral_tablePart _ _ hI] at h
  replace h := h.trans (ENNReal.tsum_eq_zero.2 fun K => ?_).le
  · have h := ENNReal.tsum_eq_zero.1 (ENNReal.tsum_eq_zero.1 (le_zero_iff.1 h) (-1)) 0
    have h1 := log_two_lt_d9
    rw [indicator_of_mem (by constructor <;> simp <;> first | linarith | constructor <;> linarith)] at h
    simp [wt] at h
  · split_ifs with hK
    · refine ENNReal.tsum_eq_zero.2 fun J => ?_
      have : (0 : ℝ) ≤ K := by exact_mod_cast hK.1
      rw [indicator_of_notMem (by simp only [mem_Iio, add_zero, not_lt]; positivity), mul_zero]
    · rfl

/-- The mass below zero for a table of one entry at zero: nothing up to `ln 2`, and one atom of mass one up to `2 ln 2`. -/
lemma lowMass_lone {x : ℝ} (h : x < 2 * log 2) : lowMass 1 (fun _ => 0) x = if log 2 ≤ x then 1 else 0 := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  rw [lowMass, ← lintegral_indicator_one measurableSet_Ico,
    lintegral_tableLaw _ (measurable_one.indicator measurableSet_Ico), tsum_eq_single (-1) fun K hK => ?_]
  · simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, indicator_apply, mem_Ico, wt]
    by_cases hx : log 2 ≤ x
    · rw [if_pos hx, if_pos (by constructor <;> simp <;> linarith)]; simp
    · rw [if_neg hx, if_neg (by simp; intro e; linarith)]; simp
  · refine ENNReal.tsum_eq_zero.2 fun J => ?_
    rw [indicator_of_notMem, mul_zero]
    rintro ⟨a, b⟩
    rcases (show K ≤ -2 ∨ 0 ≤ K by omega) with e | e
    · have : (K : ℝ) ≤ -2 := by exact_mod_cast e
      nlinarith
    · have : (0 : ℝ) ≤ K := by exact_mod_cast e
      nlinarith

/-- **Control: with no spread of the scores `δ` is a step function, and it is not convex.** -/
theorem no_spread_not_convex : ¬ ConvexOn ℝ univ (lackLow 1 (fun _ => 0) 0 0) := by
  have hd : dither 0 = Measure.dirac 0 := by simp [dither]
  have e : ∀ a, lackLow 1 (fun _ => 0) 0 0 a = lowMass 1 (fun _ => 0) a := fun a => by simp [lackLow, hd]
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  intro h
  have := h.2 (mem_univ (0.6 : ℝ)) (mem_univ (0.8 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [e, e, e, lowMass_lone (by norm_num; linarith), lowMass_lone (by linarith), lowMass_lone (by linarith),
    if_pos (by norm_num; linarith), if_neg (by linarith), if_pos (by linarith)] at this
  norm_num at this

end Glaze.Witness
