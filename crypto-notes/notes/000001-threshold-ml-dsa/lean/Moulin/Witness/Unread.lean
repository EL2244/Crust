import Moulin.Witness.Rejection
import Moulin.Witness.Test
import Moulin.OneBlock.Main
import Moulin.Rejection.Main
import Moulin.Verdict.Main
/-! # A test that does not read `θ` shows the shift, at the real sizes

Take any shift with one coordinate of at least 10, against a deviation `σ_x` of about 687,000, and let each attempt pass with chance
1/2 whatever the nonce. A real shift is `2 g c s`, so each coordinate that is not 0 has at least this size in absolute value. An environment that
counts, over `2^46` blocks, how often this coordinate passes one threshold breaks the bound of the rejection theorem. The count is
crude: the threshold comes from second moments and a pigeonhole, and the environment reads one coordinate alone. -/
noncomputable section
namespace Moulin.Witness
open Common Rejection MeasureTheory ProbabilityTheory Finset OneBlock
open scoped ENNReal

/-- Shows the shift `ν`, and passes with chance 1/2 whatever the nonce. -/
def unread (ν : RealPair) : Test Unit 1 := ⟨fun _ => ν, fun _ _ => 1 / 2, fun _ _ _ => 1 / 2⟩
/-- The bound of the rejection theorem, for all environments with at most `2^48` uses of the test `T`. -/
def Holds (T : Test Unit 1) : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (n : ℕ) (Z : Environment Ω Unit 1 n) (t : ℕ),
  (∀ h, #(used Z.σ t h) ≤ 2 ^ 48) → ∀ S, MeasurableSet S →
    chance (fun _ => T) Z t S ≤ 10021 / 10000 * chance (fun _ => T.ideal) Z t S ^ (511 / 512 : ℝ) + 1 / 2 ^ 139
/-- The real test at the small row, under the key and the challenge of `Moulin.Witness.Test`, for the opened value `v`. -/
def realAt (v : Fp) : Test Unit 1 := let T := Verdict.test .small key
  ⟨fun _ => T.ν (v, challenge), fun _ => T.p₀ (v, challenge), fun _ => T.p (v, challenge)⟩

variable (i : Fin (5 * 256))
/-- The chance over the noise that coordinate `i` of the first nonce of `β`, with the noise, lies above `t`. -/
def beyond (β : Block) (t : ℝ) : ℝ := noise.real {ε | t < (real (β.nonce 0)).1 i + ε.1 i}
def overMean (t : ℝ) : ℝ := OneBlock.mean fun β => beyond i β t
theorem noise_far : noise.real {ε | 700000 ≤ |ε.1 i|} ≤ 1 / 100 := by
  set G := gaussianReal 0 (√((variance : ℝ) / 160) ^ 2).toNNReal
  have i5 : IsProbabilityMeasure (normal 5 √((variance : ℝ) / 160)) := by unfold normal; infer_instance
  have i6 : IsProbabilityMeasure (normal 6 √((variance : ℝ) / 160)) := by unfold normal; infer_instance
  have mp : MeasurePreserving (fun ε : RealPair => ε.1 i) noise G :=
    (measurePreserving_eval _ i).comp (measurePreserving_fst (μ := normal 5 √((variance : ℝ) / 160))
      (ν := normal 6 √((variance : ℝ) / 160)))
  have h := meas_ge_le_variance_div_sq (μ := G) (X := id) (memLp_id_gaussianReal 2) (c := 700000) (by norm_num)
  simp only [G, id, integral_id_gaussianReal, sub_zero] at h
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  rw [show {ε : RealPair | 700000 ≤ |ε.1 i|} = (fun ε : RealPair => ε.1 i) ⁻¹' {y | 700000 ≤ |y|} from rfl,
    mp.measure_preimage (measurableSet_le measurable_const measurable_abs).nullMeasurableSet]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [variance_id_gaussianReal, Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]
  norm_num [variance]
theorem over_ends (β : Block) : 1 - 2 * ((real (β.nonce 0)).1 i ^ 2 / 2800000 ^ 2 + 1 / 100) ≤ beyond i β (-3500000) - beyond i β 3500000 := by
  have far := noise_far i
  have m : MeasurableSet {ε : RealPair | 700000 ≤ |ε.1 i|} := measurableSet_le measurable_const (by fun_prop)
  unfold beyond
  generalize (real (β.nonce 0)).1 i = x
  by_cases c : |x| < 2800000
  · have a : noise.real {ε | 3500000 < x + ε.1 i} ≤ noise.real {ε | 700000 ≤ |ε.1 i|} :=
      measureReal_mono fun ε h => le_abs.2 (.inl (show 700000 ≤ ε.1 i by linarith [(abs_lt.1 c).2, show 3500000 < x + ε.1 i from h]))
    have b : noise.real {ε : RealPair | 700000 ≤ |ε.1 i|}ᶜ ≤ noise.real {ε | -3500000 < x + ε.1 i} :=
      measureReal_mono fun ε h => show -3500000 < x + ε.1 i by linarith [(abs_lt.1 c).1, (abs_lt.1 (not_le.1 (show ¬ 700000 ≤ |ε.1 i| from h))).1]
    rw [probReal_compl_eq_one_sub m] at b
    have : 0 ≤ x ^ 2 / 2800000 ^ 2 := by positivity
    linarith
  · have a : noise.real {ε | 3500000 < x + ε.1 i} ≤ noise.real {ε | -3500000 < x + ε.1 i} :=
      measureReal_mono fun ε h => show -3500000 < x + ε.1 i by linarith [show 3500000 < x + ε.1 i from h]
    have : 1 ≤ x ^ 2 / 2800000 ^ 2 := by
      rw [one_le_div (by norm_num), ← sq_abs x]; exact pow_le_pow_left₀ (by norm_num) (not_lt.1 c) 2
    linarith
theorem mean_ends : 7 / 10 ≤ overMean i (-3500000) - overMean i 3500000 := by
  have c : (0 : ℝ) < Fintype.card Block := Nat.cast_pos.2 Fintype.card_pos
  have v : ∑ β : Block, (real (β.nonce 0)).1 i ^ 2 = variance * Fintype.card Block := by
    have := (nonce_moments ⟨2816 * (0 : Fin 4) + i, by omega⟩).2
    have := congrArg (Int.cast : ℤ → ℝ) this
    rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at this
    exact (sum_congr rfl fun β _ => (Int.cast_pow ..).symm).trans this
  have s := sum_le_sum fun β (_ : β ∈ univ) => over_ends i β
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_div, v, sum_const, card_univ, nsmul_eq_mul] at s
  rw [overMean, overMean, OneBlock.mean, OneBlock.mean, ← sub_div, le_div_iff₀ c]
  generalize (Fintype.card Block : ℝ) = N at s c ⊢
  rw [show (variance : ℝ) = 472433829120 by norm_num [variance]] at s
  linarith
/-- Some threshold holds a mass of `10^-6` within 10 below it. -/
theorem step_mass : ∃ t, 1 / 10 ^ 6 ≤ overMean i (t - 10) - overMean i t := by
  by_contra c
  push Not at c
  have all (m : ℕ) : overMean i (-3500000) - overMean i (-3500000 + 10 * m) ≤ m / 10 ^ 6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := c (-3500000 + 10 * (m + 1 : ℕ))
      rw [show (-3500000 + 10 * (m + 1 : ℕ) - 10 : ℝ) = -3500000 + 10 * m by push_cast; ring] at this
      push_cast at this ⊢; linarith
  have a := all 699999
  have b := c 3500000
  have := mean_ends i
  norm_num at a b this
  linarith
theorem measurable_over (t : ℝ) : MeasurableSet {o : Shown 1 | o.1 = 1 ∧ t < o.2.1 i} :=
  (measurable_fst (measurableSet_singleton 1)).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
theorem chance_over (ν : RealPair) (t : ℝ) :
    (mix fun b => history (fun _ => unread ν) once (fun _ => b) 1).real {h | h.2 0 ∈ {o : Shown 1 | o.1 = 1 ∧ t < o.2.1 i}} =
      overMean i (t - ν.1 i) / 2 := by
  have hE := measurable_over i t
  rw [Measure.real, mix_apply, overMean, OneBlock.mean, div_right_comm, sum_div,
    ← toReal_mean (fun b => beyond i b (t - ν.1 i) / 2) fun b => div_nonneg measureReal_nonneg zero_le_two, sum_congr rfl fun b _ => ?_]
  rw [history_once _ _ hE, Witness.attempt_pass _ _ hE (by simp), div_eq_mul_one_div, mul_comm (beyond ..),
    ENNReal.ofReal_mul (by norm_num), beyond, ofReal_measureReal (measure_ne_top _ _)]
  refine congrArg (fun S => ENNReal.ofReal (1 / 2) * noise S) (Set.ext fun ε => ?_)
  change (_ ∧ t < (real (b.nonce 0)).1 i + ν.1 i + ε.1 i) ↔ t - ν.1 i < _
  exact ⟨fun h => by linarith [h.2], fun h => ⟨rfl, by linarith⟩⟩
theorem over_anti {t t' : ℝ} (h : t ≤ t') : overMean i t' ≤ overMean i t :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => measureReal_mono (μ := noise) (fun _ e => h.trans_lt e) (measure_ne_top _ _)) (Nat.cast_nonneg _)
/-- The control: with no rejection, each shift with a coordinate of 10 or more breaks the bound within `2^48` uses. -/
theorem unread_fails (ν : RealPair) (i) (h : 10 ≤ ν.1 i) : ¬ Holds (unread ν) := fun H => by
  have proper (ν) : Proper (unread ν) := ⟨fun _ _ _ => by norm_num [unread], fun _ _ => by norm_num [unread]⟩
  have := fun ν b => history_prob (proper ν) once (fun _ => b) 1
  obtain ⟨t, ht⟩ := step_mass i
  obtain ⟨Ω', _, Z', t', φ, hφ, rep⟩ := exists_repeat once 1 (2 ^ 46)
  have key (E) (hE : MeasurableSet E) (ν) : Measure.pi (fun _ => mix fun b => history (fun _ => unread ν) once (fun _ => b) 1) E =
      chance (fun _ => unread ν) Z' t' (φ ⁻¹' E) := by
    rw [pi_mix, chance_eq, mix_apply, mix_apply]
    rw [sum_congr rfl fun β _ => (Measure.map_apply hφ hE).symm.trans (congrArg (· E) (rep _ (proper ν) β))]
  have R := repetition _ (mix fun b => history (fun _ => unread ν) once (fun _ => b) 1)
    (mix fun b => history (fun _ => unread 0) once (fun _ => b) 1) (2 ^ 46)
    (fun ε => 10021 / 10000 * ε ^ (511 / 512 : ℝ) + 1 / 2 ^ 139) (fun x y hxy => by dsimp only; gcongr)
    (fun E hE => by
      rw [key E hE, key E hE]
      exact H Ω' _ Z' t' (fun _ => (card_le_univ _).trans (by simp)) _ (hφ hE))
    {h | h.2 0 ∈ {o : Shown 1 | o.1 = 1 ∧ t < o.2.1 i}}
    (((measurable_pi_apply 0).comp measurable_snd) (measurable_over i t))
  rw [chance_over, chance_over, Prod.fst_zero, Pi.zero_apply, sub_zero] at R
  have d : 1 / 10 ^ 6 / 2 ≤ overMean i (t - ν.1 i) / 2 - overMean i t / 2 := by linarith [over_anti i (show t - ν.1 i ≤ t - 10 by linarith)]
  generalize overMean i (t - ν.1 i) / 2 - overMean i t / 2 = x at d R
  have u : Real.exp (-(((2 ^ 46 : ℕ) : ℝ) * x ^ 2 / 2)) ≤ 1 / 9 := by
    have := pow_le_pow_left₀ (by norm_num) d 2
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    norm_num at this ⊢; linarith
  have u0 := (Real.exp_pos (-(((2 ^ 46 : ℕ) : ℝ) * x ^ 2 / 2))).le
  generalize Real.exp (-(((2 ^ 46 : ℕ) : ℝ) * x ^ 2 / 2)) = w at u u0 R
  have r : w ^ (511 / 512 : ℝ) ≤ 1 / 3 := (Real.rpow_le_rpow u0 u (by norm_num)).trans
    ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (show (1 / 2 : ℝ) ≤ 511 / 512 by norm_num)).trans_eq (by
      rw [← Real.sqrt_eq_rpow, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))
  have e1 : (10021 / 10000 : ℝ≥0∞) = ENNReal.ofReal (10021 / 10000) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e2 : (1 / 2 ^ 139 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 ^ 139) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  rw [ENNReal.ofReal_rpow_of_nonneg u0 (by norm_num), e1, e2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at R
  have : (1 / 2 ^ 139 : ℝ) ≤ 1 / 100 := by norm_num
  linarith
/-- Witness and control at one real shift: the real test keeps the bound, and a test that shows the same shift without reading `θ` breaks it. -/
theorem real_against_unread (v : Fp) : Holds (realAt v) ∧ ¬ Holds (unread ((realAt v).ν ())) := by
  refine ⟨fun Ω _ n Z t few S hS => ?_, unread_fails _ 1 ?_⟩
  · have F := verdict.2.2.2.1 .small (by simp) key key_passes
    have fair : (realAt v).Fair Row.small.B := ⟨fun _ => F.shift_le _, fun _ => F.p₀_nonneg _, fun _ => F.p₀_pos _, fun _ => F.p₀_le _,
      fun _ => F.room _, fun _ => F.p_nonneg _, fun _ => F.p_le _, fun _ => F.shut _, fun _ => F.window _, fun _ => F.above_le _,
      fun _ => F.above_ge _⟩
    exact (rejection 1 le_rfl).2.1 Unit Ω n _ (fun _ => Row.small.B) (fun _ => ⟨by norm_num [Row.small], by norm_num [Row.small], fair⟩)
      Z t (2 ^ 48) (by norm_num) few S hS
  · change 10 ≤ (1 - 1 / (P : ℝ))⁻¹ * ((shift .small challenge.1 key).1 1 : ℤ)
    rw [shift_value]; norm_num [P]
end Moulin.Witness
