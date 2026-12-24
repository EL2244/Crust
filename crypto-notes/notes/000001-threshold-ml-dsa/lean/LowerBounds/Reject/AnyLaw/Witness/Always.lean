import LowerBounds.Reject.AnyLaw.Witness.Box
/-! # Controls: the test that always passes

With no test and no check every attempt passes. At a small error this breaks the three bounds, so a key-free proof is
needed. At the error 1 it has such a proof, the simulation 0, so the condition on `x` is needed too. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Witness
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

/-- The test that always passes, on pieces uniform on `0, 1`. -/
def always (T : ℕ) : Test T Unit Bool ℤ where
  toParties := box T 1 fun _ => 1
  acc _ _ := 1

/-- The protocol with no message, which always passes. -/
def silent (T : ℕ) : Plain T Unit Bool ℤ Unit Bool where
  toParties := box T 1 fun _ => 1
  coins _ := Measure.dirac ()
  next _ _ := none
  send _ _ _ _ := true
  verdict _ _ := true

variable {T : ℕ}

theorem gain_nonneg (ε δ : ℝ) : 0 ≤ gain ε δ := by unfold gain; positivity

theorem gain_le {ε δ a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h1 : ε ≤ a ^ 2) (h2 : b ^ 2 ≤ δ) : gain ε δ ≤ a * (1 + 1 / b) := by
  unfold gain
  have := sqrt_le_iff.2 ⟨ha, h1⟩
  have := le_sqrt_of_sq_le h2
  gcongr

theorem always_ok : (always T).Ok := ⟨box_ok fun _ => le_rfl, measurable_of_countable _, fun _ _ => le_rfl⟩

theorem always_pass : (always T).passHonest = 1 := by
  have := fun i => prob_state (always_ok (T := T)).1 i ()
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac, play_honest always_ok.1]
  have e : ∀ x, (always T).both () x = 1 := fun x => one_mul _
  simp only [e, ENNReal.coe_one, lintegral_const, measure_univ, mul_one]

theorem silent_ok : (silent T).Ok :=
  ⟨box_ok fun _ => le_rfl, fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
    fun _ _ => (Set.to_countable _).measurableSet, fun _ => (Set.to_countable _).measurableSet,
    fun _ _ _ => (Set.to_countable _).measurableSet⟩

theorem passes_silent (x : Fin T → (Bool × ℤ) × Unit) (tr : List Bool) : (silent T).Passes () x tr ↔ tr = [] := by
  have e : ∀ t, (silent T).run () x t = [] := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Plain.run]; exact ih
  simp only [Plain.Passes, e]
  simp [eq_comm, silent]

theorem prob_silent : IsProbabilityMeasure ((silent T).play ()) := by
  have := fun i => prob_state (silent_ok (T := T)).1 i ()
  have := (silent_ok (T := T)).2.1
  unfold Plain.play; infer_instance

theorem silent_pass : (silent T).pass = 1 := by
  have := prob_silent (T := T)
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac]
  simp only [passes_silent, exists_eq, ofPred_true, Measure.restrict_univ]
  change ∫⁻ _, ((1 : ℝ≥0) : ℝ≥0∞) ∂(silent T).play () = 1
  simp

theorem mass_shift (j : Fin T) (u : Bool) :
    ∫⁻ z, ENNReal.ofReal (hell ((box T 1 fun _ => 1).piece j () (z - (box T 1 fun _ => 1).shift () u) * 1) (0 : ℝ≥0))
      ∂Measure.count = 1 := by
  simp only [mul_one, NNReal.coe_zero, hell_zero (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [lintegral_sub_right_eq_self fun y => (((box T 1 fun _ => 1).piece j () y : ℝ≥0) : ℝ≥0∞)]
  exact ((box_ok fun _ => le_rfl).2.2.2.1 j).2 ()

theorem always_error (j : Fin T) (B : Fin T → Unit → Set (Bool × ℤ)) (hB : ∀ i, (always T).Allowed i (B i)) :
    (always T).simError j B (fun _ => 0) = 1 := by
  have := fun i => prob_state (always_ok (T := T)).1 i ()
  have := fun i => cond_isProbabilityMeasure ((hB i).2 ())
  have : IsProbabilityMeasure ((always T).playDist B ()) := by unfold Test.playDist; infer_instance
  have := (always_ok (T := T)).1.2.2.1 j
  have e : ∀ (x : Fin T → Bool × ℤ) u, ∫⁻ z, ENNReal.ofReal (hell ((always T).density j ()
      (fun s => (always T).both () (update x j s)) u z) (0 : ℝ≥0)) ∂(always T).vol = 1 := fun x u => by
    rw [← mass_shift j u]
    refine lintegral_congr fun z => ?_
    simp [Parties.density, Test.both, always, box]
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac]
  simp only [e, lintegral_const, measure_univ, mul_one]

theorem silent_error (j : Fin T) : (silent T).simError j (fun _ _ => 0) = 1 := by
  have := prob_silent (T := T)
  have := (silent_ok (T := T)).1.2.2.1 j
  have e : ∀ (x : Fin T → (Bool × ℤ) × Unit) u, ∑' tr, ∫⁻ z, ENNReal.ofReal (hell ((silent T).density j ()
      ((silent T).chance j () x tr) u z) (0 : ℝ≥0)) ∂(silent T).vol = 1 := fun x u => by
    rw [tsum_eq_single [] fun tr htr => by simp [Parties.density, Plain.chance, passes_silent, htr, hell_self],
      ← mass_shift j u]
    refine lintegral_congr fun z => ?_
    simp only [Parties.density, Plain.chance, passes_silent]
    simp [silent, box]
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac]
  simp only [e, lintegral_const, measure_univ, mul_one]

theorem lt_of_real {a : ℝ≥0} {b : ℝ} (h : (a : ℝ) < b) : (a : ℝ≥0∞) < ENNReal.ofReal b * 1 := by
  rw [mul_one, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (a.coe_nonneg.trans_lt h)).2 h

theorem mass_low {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ 1 / 2) (j : Fin T) (d : Unit) :
    ∫⁻ z, (always T).low δ j d z ∂(always T).vol ≤ (1 / 2 : ℝ≥0) := by
  refine le_of_eq ((lintegral_congr fun z => low_box (cap := fun _ => 1) h0 h j z).trans (mass_inner.trans ?_))
  norm_num

/-- **Control: the proof must be key-free.** At two parties, `ε = 2^-64` and `δ = 1/4`, the test that always passes meets
every other premise of the three bounds and breaks each of them. -/
theorem control_always :
    ((silent 2).Ok ∧ (2 : ℕ) * gain (1 / 2 ^ 64) (1 / 4) < 1 ∧
      ((silent 2).kept fun d z => ∏ j, (silent 2).low (1 / 4) j d (z j)) <
        ENNReal.ofReal ((1 - (2 : ℕ) * gain (1 / 2 ^ 64) (1 / 4)) * (1 - gain (1 / 2 ^ 64) (1 / 4)) ^ 2) * (silent 2).pass) ∧
    (always 2).Ok ∧ (gain ((2 : ℕ) * (1 / 2 ^ 64)) (1 / 4) < 1 ∧ (always 2).kept ((always 2).lowJoint (1 / 4)) <
        ENNReal.ofReal ((1 - gain ((2 : ℕ) * (1 / 2 ^ 64)) (1 / 4)) ^ 2) * (always 2).passHonest) ∧
      gain (1 / 2 ^ 64) (1 / 4) < 1 ∧ (∀ j d, ∫⁻ z, (always 2).low (1 / 4) j d z ∂(always 2).vol ≤ (1 / 2 : ℝ≥0)) ∧
        ∏ _ : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
          ENNReal.ofReal ((1 - gain (1 / 2 ^ 64) (1 / 4)) ^ (2 * 2)) * (always 2).passHonest := by
  have h1 := gain_le (ε := 1 / 2 ^ 64) (δ := 1 / 4) (a := 1 / 300) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := gain_le (ε := (2 : ℕ) * (1 / 2 ^ 64)) (δ := 1 / 4) (a := 1 / 300) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  generalize gain (1 / 2 ^ 64) (1 / 4) = x at h1 ⊢
  generalize gain ((2 : ℕ) * (1 / 2 ^ 64)) (1 / 4) = y at h2 ⊢
  norm_num only at h1 h2
  have a1 : (99 / 100 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have a2 : (99 / 100 : ℝ) ^ 2 ≤ (1 - y) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have a3 : (99 / 100 : ℝ) ^ (2 * 2) ≤ (1 - x) ^ (2 * 2) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  refine ⟨⟨silent_ok, by push_cast; linarith, ?_⟩, always_ok, ⟨by linarith, ?_⟩, by linarith,
    mass_low (by norm_num) (by norm_num), ?_⟩
  · rw [silent_pass]
    refine ((kept_low (by norm_num) (by norm_num)).trans value_one).trans_lt (lt_of_real ?_)
    push_cast; nlinarith
  · rw [always_pass]
    refine ((kept_lowJoint (by norm_num) (by norm_num)).trans value_one).trans_lt (lt_of_real ?_)
    push_cast; linarith
  · rw [always_pass, ← ENNReal.ofNNReal_finsetProd]
    refine lt_of_real ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; linarith

/-- **Control: the condition on `x` cannot be dropped.** At one party, `ε = 1` and `δ = 1/4`, where `x = 3`, the test that always passes is
key-free, meets every other premise of the three bounds and breaks each of them. -/
theorem control_large :
    gain 1 (1 / 4) = 3 ∧ ((silent 1).Ok ∧ (silent 1).KeyFree 1 ∧
      ((silent 1).kept fun d z => ∏ j, (silent 1).low (1 / 4) j d (z j)) <
        ENNReal.ofReal ((1 - (1 : ℕ) * gain 1 (1 / 4)) * (1 - gain 1 (1 / 4)) ^ 1) * (silent 1).pass) ∧
    (always 1).Ok ∧ ((always 1).KeyFreeChecked 1 ∧ (always 1).kept ((always 1).lowJoint (1 / 4)) <
        ENNReal.ofReal ((1 - gain ((1 : ℕ) * 1) (1 / 4)) ^ 2) * (always 1).passHonest) ∧
      (always 1).KeyFree 1 ∧ (∀ j d, ∫⁻ z, (always 1).low (1 / 4) j d z ∂(always 1).vol ≤ (1 / 2 : ℝ≥0)) ∧
        ∏ _ : Fin 1, ((1 / 2 : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal ((1 - gain 1 (1 / 4)) ^ (2 * 1)) * (always 1).passHonest := by
  have h : gain 1 (1 / 4) = 3 := by
    rw [gain, sqrt_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num
  have hu : ∀ i, (always 1).Allowed i fun _ => univ := fun i => ⟨MeasurableSet.univ, fun d => by
    have := prob_state (always_ok (T := 1)).1 i d
    simp⟩
  rw [Nat.cast_one, one_mul, one_mul, h]
  refine ⟨rfl, ⟨silent_ok, fun j => ⟨fun _ _ => 0, fun _ => measurable_const, by simp [silent_error, silent_pass]⟩, ?_⟩, always_ok,
    ⟨fun j => ⟨fun _ => 0, measurable_const, by simp [always_error j _ hu, always_pass]⟩, ?_⟩,
    fun j B hB _ => ⟨fun _ => 0, measurable_const, by simp [always_error j B hB, always_pass]⟩,
    mass_low (by norm_num) (by norm_num), ?_⟩
  · rw [silent_pass]
    exact ((kept_low (by norm_num) (by norm_num)).trans value_one).trans_lt (lt_of_real (by norm_num))
  · rw [always_pass]
    exact ((kept_lowJoint (by norm_num) (by norm_num)).trans value_one).trans_lt (lt_of_real (by norm_num))
  · rw [always_pass, ← ENNReal.ofNNReal_finsetProd]
    exact lt_of_real (by norm_num)

end LowerBounds.Reject.AnyLaw.Witness
