import Moulin.Statement.Rejection
/-! # The rejection game can be played, and its hypothesis is needed

An environment uses one attempt and asks whether it passed. For a test with no shift and a constant probability `p`, this
event has probability `p`. With `p = p₀` the test is fair. With `p₀ = 1/2` and `p = 3/5` it meets every clause of
`Test.Fair` but the two that tie `p` to `p₀ exp θ` from above, and the conclusion of the theorem fails. -/
noncomputable section
namespace Moulin.Witness
open Common Rejection MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

def constant (p₀ p : ℝ) : Test Unit 1 := ⟨fun _ => 0, fun _ _ => p₀, fun _ _ _ => p⟩
/-- Uses attempt 0 of the one block at the first step, and is idle after it. -/
def once : Environment Unit Unit 1 1 where
  coins := Measure.dirac ()
  prob := inferInstance
  σ t _ := if t = 0 then some (0, 0, ()) else none
  measurable _ _ := MeasurableSet.const _
  once t h i j a e := by
    obtain rfl : t = 0 := by by_contra n; simp [n] at e
    exact notMem_empty _
def passed : Set (History Unit 1 1) := {h | (h.2 0).1 = 1}
theorem measurable_passed : MeasurableSet passed :=
  (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)) (measurableSet_singleton 1)
theorem theta_zero (x : Pair) : theta 0 x = 0 := by simp [theta, dot]
theorem constant_fair : (constant (1 / 2) (1 / 2)).Fair (1 / 20) := by
  have e : Real.exp (9 * (1 / 20)) ≤ 1.9 := by
    have := Real.exp_bound' (x := 9 * (1 / 20)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this ⊢
    linarith
  refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ => ?_, fun _ _ => ?_,
    fun _ _ _ => id, fun _ _ _ _ _ => ?_, fun _ _ _ h _ => ?_, fun _ _ h _ => ?_⟩ <;>
    simp only [constant, theta_zero, Fin.sum_univ_one] at *
  · simp only [dot, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]; positivity
  all_goals first | linarith | norm_num
instance : IsProbabilityMeasure noise := by unfold noise normal; infer_instance
/-- After the one step, the history shows what the attempt showed. -/
theorem history_once (T : Test Unit 1) (β : Fin 1 → Block) {E : Set (Shown 1)} (hE : MeasurableSet E) :
    history (fun _ => T) once β 1 {h | h.2 0 ∈ E} = T.attempt () ((β 0).nonce 0) E := by
  have m : Measurable fun o : Shown 1 => (((), Fin.snoc Fin.elim0 o) : History Unit 1 1) :=
    measurable_const.prodMk (Measurable.of_eval fun i => by
      obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
      simp only [Fin.snoc_last]; exact measurable_id)
  have sub : Subsingleton (History Unit 1 0) := inferInstanceAs (Subsingleton (Unit × (Fin 0 → _)))
  have h0 : history (fun _ => T) once β 0 = Measure.dirac ((), Fin.elim0) :=
    Measure.map_dirac' (measurable_of_subsingleton_codomain _) ()
  rw [history, h0, Measure.dirac_bind (measurable_of_countable _)]
  exact Measure.map_apply m (((measurable_pi_apply 0).comp measurable_snd) hE)
/-- An event that no rejected attempt meets has the probability of a pass times that of the response. -/
theorem attempt_pass (T : Test Unit 1) (x : Pair) {E : Set (Shown 1)} (hE : MeasurableSet E) (h0 : (0, 0) ∉ E) :
    T.attempt () x E = ENNReal.ofReal (T.p () 0 x) * noise {ε | (1, real x + T.ν () + ε) ∈ E} := by
  have m : Measurable fun ε : RealPair => (((0 : Fin 1).succ, real x + T.ν () + ε) : Shown 1) := by fun_prop
  rw [Test.attempt, Fin.sum_univ_one, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.map_apply m hE,
    Measure.dirac_apply' _ hE, Set.indicator_of_notMem h0, smul_zero, add_zero]
  rfl
theorem mean_le {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ≥0∞) (c : ℝ≥0∞) :
    ((∀ i, f i ≤ c) → (∑ i, f i) / Fintype.card ι ≤ c) ∧ ((∀ i, c ≤ f i) → c ≤ (∑ i, f i) / Fintype.card ι) := by
  have z : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : (∑ _i : ι, c) / Fintype.card ι = c := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc, ENNReal.div_self z (ENNReal.natCast_ne_top _), mul_one]
  exact ⟨fun h => (ENNReal.div_le_div_right (sum_le_sum fun i _ => h i) _).trans_eq e,
    fun h => e.symm.trans_le (ENNReal.div_le_div_right (sum_le_sum fun i _ => h i) _)⟩
theorem chance_passed (p₀ p : ℝ) : chance (fun _ => constant p₀ p) once 1 passed = ENNReal.ofReal p := by
  have hE : MeasurableSet {o : Shown 1 | o.1 = 1} := measurable_fst (measurableSet_singleton 1)
  have one (β : Fin 1 → Block) : history (fun _ => constant p₀ p) once β 1 passed = ENNReal.ofReal p := by
    refine (history_once _ β hE).trans ?_
    rw [attempt_pass _ _ hE (show ¬ (0 : Fin 2) = 1 by decide)]
    simp [constant]
  exact le_antisymm ((mean_le _ _).1 fun β => (one β).le) ((mean_le _ _).2 fun β => (one β).ge)
/-- The control: a test that passes with probability 3/5 against a public 1/2 breaks the bound. -/
theorem unfair_fails : ¬ chance (fun _ => constant (1 / 2) (3 / 5)) once 1 passed ≤
    10021 / 10000 * chance (fun _ => (constant (1 / 2) (3 / 5)).ideal) once 1 passed ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 := by
  rw [show (constant (1 / 2) (3 / 5)).ideal = constant (1 / 2) (1 / 2) from rfl, chance_passed, chance_passed, not_le,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  have h : (1 / 2 : ℝ) ^ (511 / 512 : ℝ) ≤ 11 / 20 := by
    rw [show (511 / 512 : ℝ) = ((511 : ℕ) : ℝ) * ((512 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_mul (by norm_num), Real.rpow_natCast,
      Real.rpow_inv_le_iff_of_pos (by positivity) (by norm_num) (by norm_num), Real.rpow_natCast]
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : (1 / 2 : ℚ) ^ 511 ≤ (11 / 20) ^ 512)
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this
  have e1 : (10021 / 10000 : ℝ≥0∞) = ENNReal.ofReal (10021 / 10000) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e2 : (1 / 2 ^ 139 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 ^ 139) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  rw [e1, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have : (1 / 2 ^ 139 : ℝ) ≤ 1 / 100 := by norm_num
  linarith

/-! ## A shift with no rejection shows -/
/-- Passes with probability 1/2 whatever the nonce, under a shift of `10^11` on one coordinate. -/
def blind : Test Unit 1 := ⟨fun _ => (fun i => if i = 0 then 10 ^ 11 else 0, 0), fun _ _ => 1 / 2, fun _ _ _ => 1 / 2⟩
def high : Set (Shown 1) := {o | 5 * 10 ^ 10 < o.2.1 0}
theorem value_le (ω : Source) : |ω.value| ≤ 200000 := by
  have s (w : Fin 14 → ℤ) : |∑ k, w k * sign (ω.1 k)| ≤ ∑ k, |w k| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by rw [abs_mul]; cases ω.1 k <;> simp [sign])
  have a := s weightA; have b := s weightB
  rw [show ∑ k, |weightA k| = 56090 by decide] at a
  rw [show ∑ k, |weightB k| = 14728 by decide] at b
  have n0 : (0 : ℤ) ≤ ∑ k, if ω.2 k then 1 else 0 := sum_nonneg fun k _ => by split <;> norm_num
  have n7 : (∑ k, if ω.2 k then 1 else 0 : ℤ) ≤ ∑ _k : Fin 7, 1 := sum_le_sum fun k _ => by split <;> norm_num
  rw [show ∑ _k : Fin 7, (1 : ℤ) = 7 by decide] at n7
  unfold Source.value
  generalize ∑ k, weightA k * sign (ω.1 k) = u at a ⊢
  generalize ∑ k, weightB k * sign (ω.1 k) = v at b ⊢
  generalize (∑ k, if ω.2 k then 1 else 0 : ℤ) = n at n0 n7 ⊢
  have h1 : |u / 2| ≤ 56090 := by rw [abs_le] at a ⊢; omega
  have h2 : |v / 2| ≤ 14728 := by rw [abs_le] at b ⊢; omega
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg n0]
  nlinarith [abs_nonneg (v / 2)]
theorem mixed_le (β : Block) (g : Fin 11264) : |β.mixed g| ≤ 11264 * 200000 := by
  have m (h : Fin 11264) : |mixer g h| = 1 := by unfold mixer paley; split_ifs <;> norm_num
  have s : |sign (β.1 g)| = 1 := by cases β.1 g <;> rfl
  rw [Block.mixed, abs_mul, s, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 200000 fun h _ => ?_).trans_eq ?_)
  · rw [abs_mul, m, one_mul]; exact value_le _
  · rw [card_univ, Fintype.card_fin]; norm_num
theorem noise_tail : noise {ε | 4 * 10 ^ 10 ≤ |ε.1 0|} ≤ ENNReal.ofReal (1 / 100) := by
  set G := gaussianReal 0 (√((variance : ℝ) / 160) ^ 2).toNNReal
  have i5 : IsProbabilityMeasure (normal 5 √((variance : ℝ) / 160)) := by unfold normal; infer_instance
  have i6 : IsProbabilityMeasure (normal 6 √((variance : ℝ) / 160)) := by unfold normal; infer_instance
  have mp : MeasurePreserving (fun ε : RealPair => ε.1 0) noise G :=
    (measurePreserving_eval _ 0).comp (measurePreserving_fst (μ := normal 5 √((variance : ℝ) / 160))
      (ν := normal 6 √((variance : ℝ) / 160)))
  have h := meas_ge_le_variance_div_sq (μ := G) (X := id) (memLp_id_gaussianReal 2) (c := 4 * 10 ^ 10) (by norm_num)
  simp only [G, id, integral_id_gaussianReal, sub_zero] at h
  rw [show {ε : RealPair | 4 * 10 ^ 10 ≤ |ε.1 0|} = (fun ε : RealPair => ε.1 0) ⁻¹' {y | 4 * 10 ^ 10 ≤ |y|} from rfl,
    mp.measure_preimage (measurableSet_le measurable_const measurable_abs).nullMeasurableSet]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [variance_id_gaussianReal, Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]
  norm_num [variance]
/-- The control: with no rejection a large shift breaks the bound, so the game does show `x + ν + ε`. -/
theorem blind_fails : ¬ chance (fun _ => blind) once 1 {h | h.2 0 ∈ high} ≤
    10021 / 10000 * chance (fun _ => blind.ideal) once 1 {h | h.2 0 ∈ high} ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 := by
  have hE : MeasurableSet high := measurableSet_lt measurable_const (by fun_prop)
  have h0 : ((0, 0) : Shown 1) ∉ high := by simp [high]
  have x0 (β : Block) : |(real (β.nonce 0)).1 0| ≤ 10 ^ 10 := by
    have := mixed_le β ⟨2816 * (0 : Fin 4) + (0 : Fin (5 * 256)), by decide⟩
    exact (show |((β.mixed _ : ℤ) : ℝ)| ≤ ((11264 * 200000 : ℤ) : ℝ) by exact_mod_cast this).trans (by norm_num)
  have up : chance (fun _ => blind.ideal) once 1 {h | h.2 0 ∈ high} ≤ ENNReal.ofReal (1 / 100) :=
    (mean_le _ _).1 fun β => by
      rw [history_once _ β hE, attempt_pass _ _ hE h0]
      refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by norm_num [blind, Test.ideal]))).trans
        (le_trans (measure_mono fun ε h => ?_) noise_tail)
      change 5 * 10 ^ 10 < (real ((β 0).nonce 0)).1 0 + 0 + ε.1 0 at h
      change 4 * 10 ^ 10 ≤ |ε.1 0|
      exact le_abs.2 (.inl (by linarith [(abs_le.1 (x0 (β 0))).2]))
  have low : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (99 / 100) ≤ chance (fun _ => blind) once 1 {h | h.2 0 ∈ high} :=
    (mean_le _ _).2 fun β => by
      rw [history_once _ β hE, attempt_pass _ _ hE h0]
      refine mul_le_mul_right ?_ _
      have m : MeasurableSet {ε : RealPair | 4 * 10 ^ 10 ≤ |ε.1 0|} := measurableSet_le measurable_const (by fun_prop)
      refine le_trans ?_ (measure_mono (s := {ε : RealPair | 4 * 10 ^ 10 ≤ |ε.1 0|}ᶜ) fun ε h => ?_)
      · rw [prob_compl_eq_one_sub m]
        refine le_trans ?_ (tsub_le_tsub_left noise_tail 1)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · change 5 * 10 ^ 10 < (real ((β 0).nonce 0)).1 0 + 10 ^ 11 + ε.1 0
        have h' : ¬ 4 * 10 ^ 10 ≤ |ε.1 0| := h
        linarith [(abs_le.1 (x0 (β 0))).1, (abs_lt.1 (not_le.1 h')).1]
  refine fun h => absurd ((low.trans h).trans (add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow up (by norm_num)) _) le_rfl)) ?_
  have r : (1 / 100 : ℝ) ^ (511 / 512 : ℝ) ≤ 1 / 10 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (show (1 / 2 : ℝ) ≤ 511 / 512 by norm_num)).trans_eq (by
      rw [← Real.sqrt_eq_rpow, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have e1 : (10021 / 10000 : ℝ≥0∞) = ENNReal.ofReal (10021 / 10000) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e2 : (1 / 2 ^ 139 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 ^ 139) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), e1, e2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), not_le,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have : (1 / 2 ^ 139 : ℝ) ≤ 1 / 100 := by norm_num
  linarith
end Moulin.Witness
