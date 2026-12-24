import Moulin.Proof.OneBlock
/-! # The hypotheses on one block can be met, they can fail, and the repetition is needed -/
noncomputable section
namespace Moulin.OneBlock.Witness
open MeasureTheory Finset Moulin.Rejection
open scoped ENNReal

/-- The bound of the rejection theorem for up to `2^64` uses. -/
def bound (ε : ℝ≥0∞) : ℝ≥0∞ := 1034 / 1000 * ε ^ (511 / 512 : ℝ) + 1 / 2 ^ 135
/-- A coin that shows `true` with probability `p`. -/
def coin (p : ℝ) : Measure Bool := ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The hypothesis of repetition holds for two equal distributions and any number of draws. -/
def Equal : Prop := ∀ (N : ℕ) (E : Set (Fin N → Bool)),
  Measure.pi (fun _ => coin (1 / 2)) E ≤ bound (Measure.pi (fun _ => coin (1 / 2)) E)
/-- A test with no shift that accepts with probability 0.6 is fair. -/
def FairTest : Prop := (⟨fun _ => 0, fun _ _ => 0.6, fun _ _ _ => 0.6⟩ : Test Unit 1).Fair 0.04
/-- Control: coins whose chances differ by `2^-30` break the bound at `2^62` draws. -/
def Fails : Prop := ¬ ∀ E : Set (Fin (2 ^ 62) → Bool), MeasurableSet E →
  Measure.pi (fun _ => coin (1 / 2 + 1 / 2 ^ 30)) E ≤ bound (Measure.pi (fun _ => coin (1 / 2)) E)
/-- Control: on a single draw the bound leaves room for a gap of 0.01, so it says little before it is repeated. -/
def Needed : Prop := ∀ E, coin 0.51 E ≤ bound (coin (1 / 2) E)

lemma coin_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (coin p) := ⟨by
  simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩
lemma coin_true {p : ℝ} (h0 : 0 ≤ p) : (coin p).real {true} = p := by simp [coin, Measure.real, h0]
lemma factor : (1034 / 1000 : ℝ≥0∞) = ENNReal.ofReal (1034 / 1000) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
lemma le_bound {x : ℝ≥0∞} (h : x ≤ 1) : 1034 / 1000 * x ≤ bound x := by
  refine le_add_right ?_
  gcongr
  simpa using ENNReal.rpow_le_rpow_of_exponent_ge (y := 1) (z := 511 / 512) h (by norm_num)

theorem equal : Equal := fun N E => by
  have := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  refine le_trans ?_ (le_bound prob_le_one)
  rw [factor]
  exact le_mul_of_one_le_left' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))

theorem fairTest : FairTest := by
  have h0 : ∀ x, theta 0 x = 0 := fun x => by simp [theta, dot]
  have he : Real.exp (9 * 0.04) ≤ 1 / (1 - 9 * 0.04) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  refine ⟨fun _ => ?_, fun _ _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
    fun _ _ _ => by norm_num, fun _ _ => by norm_num, fun _ _ _ => by norm_num, fun _ _ x _ _ => ?_,
    fun _ _ x h _ => ?_, fun _ x h _ => ?_⟩
  · simp only [dot, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]; positivity
  · simp only [univ_unique, sum_singleton]; norm_num at he ⊢; linarith
  · simp only [h0, Real.exp_zero, mul_one, sub_self, abs_zero]; positivity
  · rw [h0] at h; norm_num at h
  · rw [h0] at h; norm_num at h

theorem fails : Fails := fun h => by
  have := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  have := coin_prob (p := 1 / 2 + 1 / 2 ^ 30) (by norm_num) (by norm_num)
  have hm : Monotone bound := fun x y hxy => by unfold bound; gcongr
  have := gap_of (repetition_holds _ _ _ (2 ^ 62) bound hm h {true} MeasurableSet.of_discrete)
  rw [coin_true (by norm_num), coin_true (by norm_num), gap] at this
  norm_num at this

theorem needed : Needed := fun E => by
  have := coin_prob (p := 1 / 2) (by norm_num) (by norm_num)
  refine le_trans ?_ (le_bound prob_le_one)
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, factor,
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1034 / 1000 by norm_num)]
  gcongr <;> norm_num
end Moulin.OneBlock.Witness
