import Pingo.Scores.Proof.Twist.Chernoff
import Pingo.Scores.Proof.Ends

/-! # Lemma R: the price of the two rules that keep a vector -/
noncomputable section
namespace Pingo.Scores.Twist
open MeasureTheory ProbabilityTheory Real Finset Filter Classical Glaze Pingo.Scores.Proof
open scoped ENNReal Topology

theorem pi_le' {ι X : Type} [Fintype ι] [MeasurableSpace X] {ν ν' : ι → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] {k : ι → ℝ} (h : ∀ i, ν i ≤ ENNReal.ofReal (k i) • ν' i) :
    Measure.pi ν ≤ (∏ i, ENNReal.ofReal (k i)) • Measure.pi ν' := by
  haveI : ∀ i, IsFiniteMeasure (ENNReal.ofReal (k i) • ν' i) := fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  have e : Measure.pi (fun i => ENNReal.ofReal (k i) • ν' i) = (∏ i, ENNReal.ofReal (k i)) • Measure.pi ν' :=
    Measure.pi_eq fun s _ => by simp [Measure.pi_pi, prod_mul_distrib]
  rw [← e]
  refine Measure.le_iff.2 fun s hs => ?_
  have : (Measure.pi ν).toOuterMeasure ≤ OuterMeasure.pi fun i => (ENNReal.ofReal (k i) • ν' i).toOuterMeasure :=
    OuterMeasure.le_pi.2 fun t _ => (Measure.pi_pi ν t).trans_le (prod_le_prod' fun i _ => h i (t i))
  exact (this s).trans_eq (by rw [Measure.pi_def, toMeasure_apply _ _ hs])

theorem smul_mono {X : Type} [MeasurableSpace X] {a b : ℝ≥0∞} (h : a ≤ b) (μ : Measure X) : a • μ ≤ b • μ :=
  Measure.le_iff'.2 fun s => mul_le_mul_left h (μ s)

/-! ## The chi distribution near zero -/

theorem upperPart_one : upperPart 1 0 = 1 := by
  have d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -exp (-x ^ 2 / 2)) (x ^ 1 * exp (-x ^ 2 / 2)) x := fun x _ => by
    refine ((((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp).fun_neg).congr_deriv ?_
    push_cast; ring
  have t : Tendsto (fun x : ℝ => -exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine (squeeze_zero' ?_ ?_ tendsto_exp_neg_atTop_nhds_zero).neg <;> filter_upwards [eventually_ge_atTop 2] with x hx
    · positivity
    · exact exp_le_exp.2 (by nlinarith)
  have := integral_Ioi_of_hasDerivAt_of_tendsto' d (integrable_part 1).integrableOn t
  rw [upperPart, this]; simp

/-- A lower bound on `∫₀^∞ x^k e^{-x²/2} dx`. -/
def totalLo : ℕ → ℚ
  | 0 => 1.2533
  | 1 => 1
  | k + 2 => (k + 1) * totalLo k

theorem totalLo_le : ∀ k, 0 < totalLo k ∧ (totalLo k : ℝ) ≤ upperPart k 0
  | 0 => ⟨by norm_num [totalLo], by rw [upperPart_zero_zero, totalLo]; push_cast; linarith [root_mem.1]⟩
  | 1 => ⟨one_pos, by rw [upperPart_one, totalLo, Rat.cast_one]⟩
  | k + 2 => ⟨mul_pos (by positivity) (totalLo_le k).1, by
      rw [upperPart_step, zero_pow k.succ_ne_zero, zero_mul, zero_add, totalLo]; push_cast
      exact mul_le_mul_of_nonneg_left (totalLo_le k).2 (by positivity)⟩

theorem chiTotal_ge (k : ℕ) : (totalLo k : ℝ) ≤ chiTotal (k + 1) := by
  have e : ∫⁻ x in Set.Ioi 0, .ofReal (chiDensity (k + 1) x) = .ofReal (upperPart k 0) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_part k).integrableOn (ae_restrict_of_forall_mem measurableSet_Ioi
      fun x hx => mul_nonneg (pow_nonneg (le_of_lt hx) _) (exp_pos _).le)).symm
  rw [chiTotal, e, ENNReal.toReal_ofReal (upperPart_nonneg le_rfl _)]
  exact (totalLo_le k).2

theorem tail_sub_le (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    tail (k + 1) a - tail (k + 1) b ≤ (b ^ (k + 1) - a ^ (k + 1)) / ((k + 1) * totalLo k) := by
  have p : (0 : ℝ) < totalLo k := Rat.cast_pos.2 (totalLo_le k).1
  have i := intervalIntegral.integral_mono_on (μ := volume) h ((continuous_chiDensity (k + 1)).intervalIntegrable a b)
    ((continuous_pow k).intervalIntegrable a b) fun x hx =>
      mul_le_of_le_one_right (pow_nonneg (ha.trans hx.1) _) (exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))
  rw [integral_pow] at i
  have n : 0 ≤ (b ^ (k + 1) - a ^ (k + 1)) / (k + 1) := div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ha h _)) (by positivity)
  rw [tail_sub k.succ_pos h, chi_Ioc k.succ_pos ha h, ← div_div]
  exact div_le_div₀ n i p (chiTotal_ge k)

theorem chi_Ici {n : ℕ} (r : ℝ) : (chiLaw n).real (Set.Ici r) = tail n r := by
  haveI : NullSingletonClass (chiLaw n) := ⟨fun x => by
    rw [chiLaw, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton]
    simp⟩
  exact (measureReal_congr Ioi_ae_eq_Ici).symm

/-! ## The figures of one length -/

/-- An upper bound on `(√m/2)^m / (m c_m)` for `m = k + 1`. -/
def short (k : ℕ) : ℚ :=
  ⌈((((k + 1) * 10 ^ 12).sqrt + 1 : ℕ) / (2 * 10 ^ 6) : ℚ) ^ (k + 1) / ((k + 1) * totalLo k) * 2 ^ 64⌉ / 2 ^ 64
/-- A lower bound on the chance to keep. -/
def keepLo (k : ℕ) : ℚ := 1 - 1.00001 * short k - ((k + 2) / 2 : ℕ) / 2 ^ 36
/-- An upper bound on the chance of the wide event without the rules. -/
def lost (k : ℕ) : ℚ := 4.5 / 2 ^ 29 * (k + 1) * short k + ((k + 2) / 2 : ℕ) / 2 ^ 36

theorem figures_ok : (∀ t : Fin 257, 0 < keepLo (256 - t)) ∧
    ∏ t : Fin 257, (1 + lost (256 - t) / keepLo (256 - t)) ≤ 1 + 3.37 / 10 ^ 7 ∧ ∏ t : Fin 257, (keepLo (256 - t))⁻¹ ≤ 8 := by
  decide +kernel

theorem le_short (k : ℕ) : (√(k + 1 : ℕ) / 2) ^ (k + 1) / ((k + 1) * totalLo k) ≤ short k := by
  have p : (0 : ℝ) < totalLo k := Rat.cast_pos.2 (totalLo_le k).1
  have s : √(k + 1 : ℕ) / 2 ≤ (((k + 1) * 10 ^ 12).sqrt + 1 : ℕ) / (2 * 10 ^ 6) := by
    have := (Nat.cast_le (α := ℝ)).2 (Nat.lt_succ_sqrt' ((k + 1) * 10 ^ 12)).le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.succ_eq_add_one] at this
    rw [le_div_iff₀ (by norm_num), show √(k + 1 : ℕ) / 2 * (2 * 10 ^ 6) = √(k + 1 : ℕ) * 10 ^ 6 by ring]
    refine le_of_sq_le_sq (by rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), ← pow_mul]; exact_mod_cast this) (Nat.cast_nonneg _)
  have c : ((((k + 1) * 10 ^ 12).sqrt + 1 : ℕ) / (2 * 10 ^ 6) : ℚ) ^ (k + 1) / ((k + 1) * totalLo k) ≤ short k := by
    rw [short, le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  refine le_trans ?_ ((Rat.cast_le (K := ℝ)).2 c)
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  gcongr

theorem slack_pow {k : ℕ} (h : k ≤ 257) : (1 + slack) ^ k ≤ 1.00001 := by
  have s : 0 ≤ slack := by unfold slack; positivity
  calc _ ≤ (1 + slack) ^ 257 := pow_le_pow_right₀ (by linarith) h
    _ ≤ exp slack ^ 257 := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp slack]) _
    _ = exp (257 * slack) := by rw [← exp_nat_mul]; norm_num
    _ ≤ 1 / (1 - 257 * slack) := exp_bound_div_one_sub_of_interval (by positivity) (by unfold slack; norm_num)
    _ ≤ _ := by unfold slack; norm_num

theorem shell_le {k : ℕ} (hk : k ≤ 256) :
    1 - tail (k + 1) (√(k + 1 : ℕ) / 2 * (1 + slack)) ≤ 1.00001 * short k ∧
    tail (k + 1) (√(k + 1 : ℕ) / 2 * (1 - slack)) - tail (k + 1) (√(k + 1 : ℕ) / 2 * (1 + slack)) ≤
      4.5 / 2 ^ 29 * (k + 1) * short k := by
  have s0 : 0 ≤ slack := by unfold slack; positivity
  have s1 : slack ≤ 1 := by unfold slack; norm_num
  have p : (0 : ℝ) < (k + 1) * totalLo k := mul_pos (by positivity) (Rat.cast_pos.2 (totalLo_le k).1)
  set ρ := √(k + 1 : ℕ) / 2
  have ρ0 : 0 ≤ ρ := by positivity
  have b := le_short k
  have b0 : 0 ≤ ρ ^ (k + 1) / ((k + 1) * totalLo k) := by positivity
  constructor
  · have := tail_sub_le k le_rfl (show 0 ≤ ρ * (1 + slack) by positivity)
    rw [tail_zero k.succ_pos, zero_pow k.succ_ne_zero, sub_zero, mul_pow, mul_comm (ρ ^ (k + 1)), mul_div_assoc] at this
    exact this.trans (mul_le_mul (slack_pow (by omega)) b b0 (by norm_num))
  · have := tail_sub_le k (mul_nonneg ρ0 (sub_nonneg.2 s1)) (show ρ * (1 - slack) ≤ ρ * (1 + slack) by gcongr; linarith)
    rw [mul_pow, mul_pow, ← mul_sub, mul_comm (ρ ^ (k + 1)), mul_div_assoc] at this
    refine this.trans (mul_le_mul ?_ b b0 (by positivity))
    have d := (le_abs_self _).trans (abs_pow_sub_pow_le (1 + slack) (1 - slack) (k + 1))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith),
      Nat.add_sub_cancel] at d
    have e := slack_pow (k := k) (by omega)
    refine d.trans ?_
    push_cast
    calc _ ≤ (1 + slack - (1 - slack)) * (k + 1) * 1.00001 :=
        mul_le_mul_of_nonneg_left e (mul_nonneg (by linarith) (by positivity))
      _ ≤ _ := by rw [mul_right_comm]; gcongr; unfold slack; norm_num

theorem measurable_words_tails (h : WordLaw) : Measurable words :=
  Measurable.of_eval fun j => h.2.1.comp (measurable_pi_apply j)

/-- The chances of the two events for one vector. -/
theorem chances (h : WordLaw) (hi : IdealLaw) (hr : Rule) (t : Fin 257) :
    (keepLo (256 - t) : ℝ) ≤ (base t).real (keptSet t) ∧
      (base t).real (wide t) ≤ (base t).real (keptSet t) + lost (256 - t) := by
  haveI := (h.2.2.2.2 t).1
  haveI := factor_prob h t
  set k := 256 - t.val
  have l : len t = k + 1 := by unfold len; omega
  have mn : Measurable fun w => ‖ideal t w‖ := (hi t).1.norm
  have law : ∀ r, (base t).real {w | r ≤ ‖ideal t w‖} = tail (k + 1) r := fun r => by
    rw [← chi_Ici, ← l, ← (hi t).2.1, map_measureReal_apply mn measurableSet_Ici]; rfl
  have small : (base t).real (⋃ j, {w | w j ∉ big}) ≤ ((k + 2) / 2 : ℕ) / 2 ^ 36 := by
    refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
    have e : ∀ j : Fin 129, (base t).real {w | w j ∉ big} = if 2 * j.val < len t then 1 / 2 ^ 36 else 0 := fun j => by
      have := (measurePreserving_eval (fun j : Fin 129 => if 2 * j.val < len t then unit else unit[|big]) j).measure_preimage
        (measurable_big h).compl.nullMeasurableSet
      rw [measureReal_def, base]
      refine (congrArg ENNReal.toReal this).trans ?_
      split_ifs
      · rw [h.2.2.2.1]; simp
      · rw [cond_apply (measurable_big h), Set.inter_compl_self]; simp
    simp only [e]
    rw [← sum_filter, sum_const, card_read_chernoff, l, nsmul_eq_mul, mul_one_div]
  have cover : (base t).real {w | √(len t) / 2 * (1 + slack) ≤ ‖ideal t w‖} ≤
      (base t).real (keptSet t) + (base t).real (⋃ j, {w | w j ∉ big}) := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (measureReal_union_le _ _)
    filter_upwards [(h.2.2.2.2 t).2] with w hw a
    by_cases b : ∀ j, w j ∈ big
    · exact .inl ((hr t w hw).2.1 b a)
    · exact .inr (Set.mem_iUnion.2 (not_forall.1 b))
  obtain ⟨a, b⟩ := shell_le (k := k) (by omega)
  rw [law, l] at cover
  rw [wide, law, l, keepLo, lost]
  push_cast at a b small cover ⊢
  constructor <;> linarith

theorem factor_of (h : WordLaw) (hi : IdealLaw) (hr : Rule) : Factor := by
  haveI := fun t => (h.2.2.2.2 t).1
  obtain ⟨f0, f1, f2⟩ := figures_ok
  have pos : ∀ t, 0 < (base t).real (keptSet t) := fun t => (Rat.cast_pos.2 (f0 t)).trans_le (chances h hi hr t).1
  have ne : ∀ t, base t (keptSet t) ≠ 0 := fun t z => (pos t).ne' (by rw [measureReal_def, z, ENNReal.toReal_zero])
  have sub : ∀ t, keptSet t ≤ᵐ[base t] wide t := fun t => (h.2.2.2.2 t).2.mono fun w hw a => (hr t w hw).1 a
  have ne' : ∀ t, base t (wide t) ≠ 0 := fun t z => ne t (measure_mono_null_ae (sub t) z)
  haveI := fun t => cond_isProbabilityMeasure (ne t)
  haveI := fun t => cond_isProbabilityMeasure (ne' t)
  have l0 : ∀ k, (0 : ℝ) ≤ lost k := fun k => by
    have : (0 : ℝ) ≤ short k := le_trans (div_nonneg (by positivity) (mul_pos (by positivity)
      (Rat.cast_pos.2 (totalLo_le k).1)).le) (le_short k)
    rw [lost]; push_cast; positivity
  refine ⟨ne, (pi_le' (ν' := fun t => (base t)[|wide t])
    (k := fun t : Fin 257 => (1 + lost (256 - t) / keepLo (256 - t) : ℚ)) fun t => ?_).trans ?_,
    (pi_le' (ν' := base) (k := fun t : Fin 257 => ((keepLo (256 - t))⁻¹ : ℚ)) fun t => ?_).trans ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, smul_smul, Measure.smul_apply, Measure.smul_apply]
    refine mul_le_mul' ?_ (Measure.restrict_mono_ae (sub t) s)
    obtain ⟨a, b⟩ := chances h hi hr t
    have p : (0 : ℝ) < keepLo (256 - t) := Rat.cast_pos.2 (f0 t)
    have w0 : 0 < (base t).real (wide t) := ENNReal.toReal_pos (ne' t) (measure_ne_top _ _)
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := wide t), ← ENNReal.ofReal_inv_of_pos (pos t),
      ← ENNReal.ofReal_inv_of_pos w0, ← ENNReal.ofReal_mul' (inv_pos.2 w0).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pos t) w0]
    push_cast
    have : (lost (256 - t) : ℝ) ≤ lost (256 - t) / keepLo (256 - t) * (base t).real (keptSet t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ p]; exact mul_le_mul_of_nonneg_left a (l0 _)
    linarith
  · refine smul_mono ?_ _
    rw [← ENNReal.ofReal_prod_of_nonneg fun t _ => by
      have := l0 (256 - t); have : (0 : ℝ) < keepLo (256 - t) := Rat.cast_pos.2 (f0 t)
      push_cast; positivity, ← Rat.cast_prod]
    refine ENNReal.ofReal_le_ofReal (((Rat.cast_le (K := ℝ)).2 f1).trans ?_)
    have : (3.37 / 10 ^ 7 : ℝ) ≤ 2 ^ (-21.5 : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [← rpow_natCast ((2 : ℝ) ^ (-21.5 : ℝ)), ← rpow_mul zero_le_two, show (-21.5 : ℝ) * (2 : ℕ) = -(43 : ℕ) by norm_num,
        rpow_neg zero_le_two, rpow_natCast]
      norm_num
    push_cast; linarith
  · refine Measure.le_iff'.2 fun s => ?_
    rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.smul_apply]
    refine mul_le_mul' ?_ (Measure.restrict_le_self s)
    rw [← ofReal_measureReal, ← ENNReal.ofReal_inv_of_pos (pos t), Rat.cast_inv]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Rat.cast_pos.2 (f0 t)) (chances h hi hr t).1)
  · refine smul_mono ?_ _
    rw [← ENNReal.ofReal_prod_of_nonneg fun t _ => Rat.cast_nonneg.2 (inv_pos.2 (f0 t)).le, ← Rat.cast_prod]
    exact (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K := ℝ)).2 f2)).trans_eq (by simp)

end Pingo.Scores.Twist
