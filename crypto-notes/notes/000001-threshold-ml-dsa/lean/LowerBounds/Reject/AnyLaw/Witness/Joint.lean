import LowerBounds.Reject.AnyLaw.Witness.Always
/-! # Control: a joint test on checked inputs

Two parties work modulo 2. A key part is 1 with chance `2^-34`, and a piece is 1 with chance 1/4. The joint cut multiplies
the ratios of the key-free density to the true one and passes with chance `min 1 (R₁ R₂ / 3)`. Its simulation is exact
unless both key parts are 1. It passes about once in 3 attempts, where the product of the envelopes has mass 1/4. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Witness
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

/-- The distribution of a piece: 0 with chance 3/4 and 1 with chance 1/4. -/
def bit (y : ZMod 2) : ℝ≥0 := if y = 0 then 3 / 4 else 1 / 4

/-- The ratio of the key-free density to the true one at the response of the state `(u, y)`. -/
def ratio (s : ZMod 2 × ZMod 2) : ℝ≥0 := bit (s.2 + s.1) / bit s.2

/-- The joint cut, with no last check. -/
def joint : Test 2 Unit (ZMod 2) (ZMod 2) where
  vol := Measure.count
  data := Measure.dirac ()
  key _ := coin 0 1 (1 / 2 ^ 34)
  shift _ u := u
  piece _ _ := bit
  keep _ _ := 1
  cap _ _ := 1
  acc _ x := min 1 (1 / 3 * ∏ i, ratio (x i))

theorem small : (1 / 2 ^ 34 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num

theorem two_cases : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide

theorem count_two (f : ZMod 2 → ℝ≥0∞) : ∫⁻ y, f y ∂Measure.count = f 0 + f 1 := by
  rw [lintegral_count, tsum_fintype]
  exact Fin.sum_univ_two f

theorem joint_ok : joint.Ok := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, fun _ => prob_coin _ _ small, fun j => ⟨measurable_of_countable _, fun d => ?_⟩,
    measurable_of_countable _, measurable_of_countable _, measurable_of_countable _, fun _ _ => le_rfl,
    fun _ _ => le_rfl⟩, measurable_of_countable _, fun _ _ => min_le_left _ _⟩
  · change SigmaFinite (Measure.count : Measure (ZMod 2)); infer_instance
  · change (Measure.count : Measure (ZMod 2)).IsAddRightInvariant; infer_instance
  · change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  · change ∫⁻ y, (bit y : ℝ≥0∞) ∂Measure.count = 1
    rw [count_two, ← ENNReal.coe_add, ENNReal.coe_eq_one]
    norm_num [bit]

theorem key_state (i : Fin 2) (u : ZMod 2) : joint.stateDist i () (Prod.fst ⁻¹' {u}) = coin 0 1 (1 / 2 ^ 34) {u} := by
  have : IsProbabilityMeasure (joint.pieceDist i ()) := ⟨by
    rw [Parties.pieceDist, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, (joint_ok.1.2.2.2.1 i).2]⟩
  exact (measurePreserving_fst (μ := joint.key i) (ν := joint.pieceDist i ())).measure_preimage
    (measurableSet_singleton _).nullMeasurableSet

theorem joint_pass : ((1 / 3 * (1 - 1 / 2 ^ 34) ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ joint.passHonest := by
  have := fun i => prob_state joint_ok.1 i ()
  change _ ≤ ∫⁻ d, _ ∂Measure.dirac ()
  rw [lintegral_dirac, play_honest joint_ok.1]
  calc ((1 / 3 * (1 - 1 / 2 ^ 34) ^ 2 : ℝ≥0) : ℝ≥0∞)
      = ∫⁻ x, (univ.pi fun _ => Prod.fst ⁻¹' {0}).indicator (fun _ => ((1 / 3 : ℝ≥0) : ℝ≥0∞)) x
          ∂Measure.pi fun i => joint.stateDist i () := by
        rw [lintegral_indicator_const (Set.to_countable _).measurableSet, Measure.pi_pi]
        simp only [key_state, coin_left (zero_ne_one (α := ZMod 2)), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ENNReal.coe_mul, ENNReal.coe_pow]
    _ ≤ _ := lintegral_mono fun x => by
        by_cases h : x ∈ univ.pi fun _ => (Prod.fst ⁻¹' {0} : Set (ZMod 2 × ZMod 2))
        · have e : ∀ i, ratio (x i) = 1 := fun i => by
            rw [ratio, show (x i).1 = 0 from h i trivial, add_zero, div_self (by unfold bit; split_ifs <;> norm_num)]
          rw [indicator_of_mem h]
          simp only [Test.both, joint, e, Finset.prod_const_one, mul_one]
          rw [min_eq_right (by rw [← NNReal.coe_le_coe]; norm_num)]
        · rw [indicator_of_notMem h]; exact zero_le

theorem joint_point (u z : ZMod 2) (t : ZMod 2 × ZMod 2) :
    hell (bit (z - u) * ((min 1 (1 / 3 * (ratio (u, z - u) * ratio t)) * 1 : ℝ≥0) : ℝ)) (1 / 3 * bit z * ratio t : ℝ≥0) ≤
      if u = 1 ∧ t.1 = 1 then 1 else 0 := by
  have h1 : ratio (1, 1) = 3 := by
    rw [ratio, show ((1, 1) : ZMod 2 × ZMod 2).2 + ((1, 1) : ZMod 2 × ZMod 2).1 = 0 from rfl]
    norm_num [bit]
  have h2 : (-1 : ZMod 2) = 1 := rfl
  obtain ⟨a, b⟩ := t
  split_ifs with h
  · refine hell_le_one ?_ ?_ <;> rcases two_cases u with rfl | rfl <;> rcases two_cases z with rfl | rfl <;>
      rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;>
      (try rw [h1]) <;> norm_num [bit, ratio, h2, NNReal.coe_min]
  · refine le_of_eq ((congrArg (hell · _) ?_).trans (hell_self _))
    rcases two_cases u with rfl | rfl <;> rcases two_cases z with rfl | rfl <;>
      rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;>
      first | exact absurd ⟨rfl, rfl⟩ h | ((try rw [h1]); norm_num [bit, ratio, h2, NNReal.coe_min])

theorem joint_error (j : Fin 2) :
    joint.simError j (fun _ _ => univ) (fun p => 1 / 3 * bit p.2.2 * ratio (p.2.1 (j + 1))) ≤
      ((1 / 2 ^ 34 * (1 / 2 ^ 34) * 2 : ℝ≥0) : ℝ≥0∞) := by
  have := fun i => prob_state joint_ok.1 i ()
  let A : Set (Fin 2 → ZMod 2 × ZMod 2) := (fun x => x (j + 1)) ⁻¹' (Prod.fst ⁻¹' {1})
  have hA : Measure.pi (fun i => joint.stateDist i ()) A = (1 / 2 ^ 34 : ℝ≥0) := by
    rw [(measurePreserving_eval (fun i => joint.stateDist i ()) (j + 1)).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet, key_state, coin_right zero_ne_one]
  have e : ∀ (x : Fin 2 → ZMod 2 × ZMod 2) u z, ENNReal.ofReal (hell (joint.density j ()
      (fun s => joint.both () (update x j s)) u z) (1 / 3 * bit z * ratio (x (j + 1)) : ℝ≥0)) ≤
      A.indicator 1 x * ({1} : Set (ZMod 2)).indicator 1 u := fun x u z => by
    have hp : ∏ i, ratio (update x j (u, z - u) i) = ratio (u, z - u) * ratio (x (j + 1)) := by
      fin_cases j <;> simp [Fin.prod_univ_two, mul_comm]
    change ENNReal.ofReal (hell (bit (z - u) *
      ((min 1 (1 / 3 * ∏ i, ratio (update x j (u, z - u) i)) * 1 : ℝ≥0) : ℝ)) _) ≤ _
    rw [hp]
    refine (ENNReal.ofReal_le_ofReal (joint_point u z _)).trans ?_
    split_ifs with h
    · simp [A, h.1, h.2]
    · simp
  change ∫⁻ d, _ ∂Measure.dirac () ≤ _
  rw [lintegral_dirac, play_honest joint_ok.1]
  refine (lintegral_mono fun x => lintegral_mono fun u => lintegral_mono fun z => e x u z).trans (le_of_eq ?_)
  change ∫⁻ x, ∫⁻ u, ∫⁻ z : ZMod 2, _ ∂Measure.count ∂coin 0 1 (1 / 2 ^ 34) ∂_ = _
  simp only [count_two, ← mul_two]
  simp_rw [lintegral_mul_const _ (measurable_of_countable _), lintegral_const_mul _ (measurable_of_countable _),
    lintegral_mul_const _ (measurable_of_countable _), lintegral_indicator_one (Set.to_countable _).measurableSet]
  rw [hA, coin_right zero_ne_one, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]

theorem joint_low (j : Fin 2) (z : ZMod 2) : joint.low (1 / 2 ^ 34) j () z ≤ (1 / 4 : ℝ≥0) := by
  have := joint_ok.1.2.2.1 j
  refine (envelope_le (joint.key j) (by norm_num) _ (z + 1) ?_).trans (le_of_eq ?_)
  · change _ ≤ coin 0 1 (1 / 2 ^ 34) {z + 1}
    rcases two_cases z with rfl | rfl
    · rw [zero_add, coin_right zero_ne_one, ENNReal.ofReal_le_coe]; norm_num
    · rw [show (1 + 1 : ZMod 2) = 0 from rfl, coin_left zero_ne_one, ENNReal.ofReal_le_coe,
        NNReal.coe_sub small]; norm_num
  · change (bit (z - (z + 1)) : ℝ≥0∞) = _
    rw [sub_add_cancel_left, show (-1 : ZMod 2) = 1 from rfl, bit, if_neg one_ne_zero]

/-- **Control: messages alone, or free inputs, are needed.** At `ε = 2^-64` and `δ = 2^-34` the joint cut is key-free on checked
inputs, and it passes more often than the bounds for plain tests and for free inputs allow. -/
theorem control_joint :
    joint.Ok ∧ joint.KeyFreeChecked (1 / 2 ^ 64) ∧ (2 : ℕ) * gain (1 / 2 ^ 64) (1 / 2 ^ 34) < 1 ∧
      (joint.kept fun d z => ∏ j, joint.low (1 / 2 ^ 34) j d (z j)) <
        ENNReal.ofReal ((1 - (2 : ℕ) * gain (1 / 2 ^ 64) (1 / 2 ^ 34)) * (1 - gain (1 / 2 ^ 64) (1 / 2 ^ 34)) ^ 2) *
          joint.passHonest ∧
      (∀ j d, ∫⁻ z, joint.low (1 / 2 ^ 34) j d z ∂joint.vol ≤ (1 / 2 : ℝ≥0)) ∧
      ∏ _ : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
        ENNReal.ofReal ((1 - gain (1 / 2 ^ 64) (1 / 2 ^ 34)) ^ (2 * 2)) * joint.passHonest := by
  have h1 := gain_le (ε := 1 / 2 ^ 64) (δ := 1 / 2 ^ 34) (a := 1 / 2 ^ 32) (b := 1 / 2 ^ 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  generalize gain (1 / 2 ^ 64) (1 / 2 ^ 34) = x at h1 ⊢
  have hx : x ≤ 1 / 100 := h1.trans (by norm_num)
  have a1 : (99 / 100 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have a3 : (99 / 100 : ℝ) ^ (2 * 2) ≤ (1 - x) ^ (2 * 2) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hp : ENNReal.ofReal (3 / 10) ≤ joint.passHonest := by
    refine le_trans ?_ joint_pass
    rw [ENNReal.ofReal_le_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_sub small]
    norm_num
  have lt : ∀ c : ℝ, 9 / 10 ≤ c → ((1 / 4 : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal c * joint.passHonest := fun c hc => by
    refine lt_of_lt_of_le ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hp)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  refine ⟨joint_ok, fun j => ⟨_, measurable_of_countable _, (joint_error j).trans (le_trans ?_ (mul_le_mul_right hp _))⟩,
    by push_cast; linarith, lt_of_le_of_lt ?_ (lt _ (by push_cast; nlinarith)), fun j d => ?_,
    lt_of_le_of_lt (le_of_eq ?_) (lt _ (by linarith))⟩
  · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · change ∫⁻ d, ∫⁻ z : Fin 2 → ZMod 2, _ * ((1 : ℝ≥0) : ℝ≥0∞) ∂(Measure.pi fun _ => Measure.count) ∂Measure.dirac () ≤ _
    rw [lintegral_dirac]
    refine (lintegral_mono fun z => mul_le_mul_left (Finset.prod_le_prod' fun j _ => joint_low j (z j)) _).trans
      (le_of_eq ?_)
    rw [lintegral_const, Measure.pi_univ, ← lintegral_one, count_two, Fin.prod_univ_two, Fin.prod_univ_two,
      ← ENNReal.coe_one, ← ENNReal.coe_add]
    norm_cast
    norm_num
  · refine (lintegral_mono fun z => joint_low j z).trans (le_of_eq ((count_two _).trans ?_))
    norm_cast
    norm_num
  · rw [Fin.prod_univ_two]
    norm_cast
    norm_num

end LowerBounds.Reject.AnyLaw.Witness
