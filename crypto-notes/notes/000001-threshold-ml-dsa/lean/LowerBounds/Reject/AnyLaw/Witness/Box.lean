import LowerBounds.Reject.AnyLaw.Witness.Basic
/-! # Uniform pieces on the integers

Each key part is 0 or 1 with chance 1/2, and each piece is uniform on `0, …, m`. A response in `1, …, m` is as likely under
both key parts. The last check is any chance that reads the sum of the responses. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Witness
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

/-- The parties: key parts 0 or 1, pieces uniform on `0, …, m`, and a check `cap` on the sum of the responses. -/
def box (T m : ℕ) (cap : ℤ → ℝ≥0) : Parties T Unit Bool ℤ where
  vol := Measure.count
  data := Measure.dirac ()
  key _ := coin false true (1 / 2)
  shift _ u := if u then 1 else 0
  piece _ _ y := if 0 ≤ y ∧ y ≤ m then 1 / (m + 1) else 0
  keep _ z := cap (∑ j, z j)
  cap _ := cap

/-- The indicator of the inner range `1, …, m`. -/
def inner (m : ℕ) (z : ℤ) : ℝ≥0 := if 1 ≤ z ∧ z ≤ m then 1 else 0

variable {T m : ℕ} {cap : ℤ → ℝ≥0}

instance : IsProbabilityMeasure (coin false true (1 / 2)) := prob_coin _ _ (by norm_num)

theorem count_Icc (a b : ℤ) (c : ℝ≥0) :
    ∫⁻ y : ℤ, ((if a ≤ y ∧ y ≤ b then c else 0 : ℝ≥0) : ℝ≥0∞) ∂Measure.count = c * ((b + 1 - a).toNat : ℝ≥0∞) := by
  have e : (fun y : ℤ => ((if a ≤ y ∧ y ≤ b then c else 0 : ℝ≥0) : ℝ≥0∞)) =
      ((Finset.Icc a b : Finset ℤ) : Set ℤ).indicator fun _ => (c : ℝ≥0∞) := by
    ext y
    by_cases h : a ≤ y ∧ y ≤ b <;> simp [h, indicator]
  rw [e, lintegral_indicator_const (Set.to_countable _).measurableSet, Measure.count_apply_finset, Int.card_Icc]

theorem box_ok (hc : ∀ z, cap z ≤ 1) : (box T m cap).Ok := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => ?_, fun j => ⟨measurable_of_countable _, fun d => ?_⟩, measurable_of_countable _,
    measurable_of_countable _, measurable_of_countable _, fun _ _ => le_rfl, fun _ z => hc z⟩
  · change SigmaFinite (Measure.count : Measure ℤ); infer_instance
  · change (Measure.count : Measure ℤ).IsAddRightInvariant; infer_instance
  · change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  · change IsProbabilityMeasure (coin false true (1 / 2)); infer_instance
  · change ∫⁻ y : ℤ, ((if 0 ≤ y ∧ y ≤ m then 1 / (m + 1) else 0 : ℝ≥0) : ℝ≥0∞) ∂Measure.count = 1
    rw [count_Icc, show ((m : ℤ) + 1 - 0).toNat = m + 1 by omega, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    push_cast
    rw [ENNReal.coe_div (by positivity)]
    push_cast
    exact ENNReal.div_mul_cancel (by simp) (by simp)

/-- On the inner range the shifted density does not read the key part. -/
theorem piece_inner (j : Fin T) (u : Bool) (z : ℤ) :
    (box T m cap).piece j () (z - (box T m cap).shift () u) * inner m z = inner m z / (m + 1) := by
  simp only [box, inner]
  by_cases h : 1 ≤ z ∧ z ≤ m
  · rw [if_pos h, if_pos (by cases u <;> simp <;> omega), mul_one]
  · simp [h]

theorem piece_pick (j : Fin T) (z : ℤ) :
    (box T m cap).piece j () (z - (box T m cap).shift () (decide (z ≤ 0))) = inner m z / (m + 1) := by
  simp only [box, inner]
  by_cases h : z ≤ 0
  · rw [if_neg (by simp [h]; omega), if_neg (by omega), zero_div]
  · by_cases h' : z ≤ m
    · rw [if_pos (by simp [h]; omega), if_pos (by omega)]
    · rw [if_neg (by simp [h]; omega), if_neg (by omega), zero_div]

theorem pick_le (j : Fin T) (u : Bool) (z : ℤ) :
    inner m z / (m + 1) ≤ (box T m cap).piece j () (z - (box T m cap).shift () u) := by
  rw [← piece_inner (cap := cap) j u]
  exact mul_le_of_le_one_right' (by unfold inner; split_ifs <;> simp)

theorem half (u : Bool) : coin false true (1 / 2) {u} = ENNReal.ofReal (1 / 2) := by
  cases u
  · rw [coin_left (by simp), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (by norm_num)]; norm_num
  · rw [coin_right (by simp), ← ENNReal.ofReal_coe_nnreal]; norm_num

/-- The envelope of a piece is its density on the inner range. -/
theorem low_box {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ 1 / 2) (j : Fin T) (z : ℤ) :
    (box T m cap).low δ j () z = (inner m z / (m + 1) : ℝ≥0) := by
  rw [← piece_pick (cap := cap) j z]
  exact envelope_eq (coin false true (1 / 2)) h0 _ (decide (z ≤ 0)) ((ENNReal.ofReal_le_ofReal h).trans (half _).ge)
    fun u => (piece_pick j z).le.trans (pick_le j u z)

/-- For small `δ` the joint envelope is the product of these. -/
theorem lowJoint_box {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ (1 / 2) ^ T) (z : Fin T → ℤ) :
    (box T m cap).lowJoint δ () z = ∏ j, ((inner m (z j) / (m + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.ofNNReal_finsetProd, ← Finset.prod_congr rfl fun j _ => piece_pick (cap := cap) j (z j)]
  refine envelope_eq (Measure.pi fun _ : Fin T => coin false true (1 / 2)) h0 _ (fun j => decide (z j ≤ 0)) ?_
    fun u => Finset.prod_le_prod' fun j _ => (piece_pick j (z j)).le.trans (pick_le j (u j) (z j))
  rw [Measure.pi_singleton]
  simp only [half, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

theorem mass_inner : ∫⁻ z : ℤ, ((inner m z / (m + 1) : ℝ≥0) : ℝ≥0∞) ∂Measure.count = (m / (m + 1) : ℝ≥0) := by
  have e : ∀ z, inner m z / (m + 1) = if 1 ≤ z ∧ z ≤ m then (1 / (m + 1) : ℝ≥0) else 0 := fun z => by
    unfold inner; split_ifs <;> simp
  simp_rw [e]
  rw [count_Icc, show ((m : ℤ) + 1 - 1).toNat = m by omega, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
  congr 1; ring

/-- The integral of the product of the envelopes against the check. -/
def value (T m : ℕ) (cap : ℤ → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z : Fin T → ℤ, (∏ j, ((inner m (z j) / (m + 1) : ℝ≥0) : ℝ≥0∞)) * cap (∑ j, z j) ∂Measure.pi fun _ => Measure.count

theorem kept_low {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ 1 / 2) :
    ((box T m cap).kept fun d z => ∏ j, (box T m cap).low δ j d (z j)) = value T m cap := by
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac]
  simp only [low_box h0 h]; rfl

theorem kept_lowJoint {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ (1 / 2) ^ T) :
    (box T m cap).kept ((box T m cap).lowJoint δ) = value T m cap := by
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac]
  simp only [lowJoint_box h0 h]; rfl

/-- If all parties keep exactly the inner responses, the chance that the check then passes is `value`. -/
theorem mean_inner (hc : ∀ z, cap z ≤ 1) :
    ∫⁻ x : Fin T → Bool × ℤ, ((∏ i, inner m ((box T m cap).response () (x i))) *
      cap (∑ i, (box T m cap).response () (x i)) : ℝ≥0) ∂Measure.pi (fun i => (box T m cap).stateDist i ()) =
      value T m cap := by
  have hp := fun i => prob_state (box_ok (T := T) (m := m) hc) i ()
  have hm := measurePreserving_pi (fun i => (box T m cap).stateDist i ())
    (fun i => ((box T m cap).stateDist i ()).map ((box T m cap).response ()))
    (f := fun _ => (box T m cap).response ()) fun i => ⟨measurable_of_countable _, rfl⟩
  have := fun i => (Measure.isProbabilityMeasure_map_iff (μ := (box T m cap).stateDist i ())
    (measurable_of_countable ((box T m cap).response ())).aemeasurable).2 inferInstance
  rw [hm.lintegral_comp (f := fun z : Fin T → ℤ => ((∏ i, inner m (z i)) * cap (∑ i, z i) : ℝ≥0))
    (measurable_of_countable _), value, lintegral_countable', lintegral_countable']
  refine tsum_congr fun z => ?_
  rw [Measure.pi_singleton, Measure.pi_singleton]
  simp only [Measure.count_singleton, Finset.prod_const_one, mul_one]
  rw [ENNReal.coe_mul, mul_right_comm, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [law_response (box_ok hc) rfl, ← lintegral_const_mul _ (measurable_of_countable _)]
  simp_rw [mul_comm (inner m (z i) : ℝ≥0∞), ← ENNReal.coe_mul, piece_inner]
  change ∫⁻ _, _ ∂coin false true (1 / 2) = _
  rw [lintegral_const, measure_univ, mul_one]

/-- With no check the value is `(m / (m + 1))^T`. -/
theorem value_one : value T m (fun _ => 1) = (((m / (m + 1) : ℝ≥0) ^ T : ℝ≥0) : ℝ≥0∞) := by
  have e : (fun z : Fin T → ℤ => (∏ j, ((inner m (z j) / (m + 1) : ℝ≥0) : ℝ≥0∞)) * ((1 : ℝ≥0) : ℝ≥0∞)) =
      (univ.pi fun _ => ((Finset.Icc 1 (m : ℤ) : Finset ℤ) : Set ℤ)).indicator
        fun _ => (((1 / (m + 1) : ℝ≥0) ^ T : ℝ≥0) : ℝ≥0∞) := by
    ext z
    rw [ENNReal.coe_one, mul_one, ← ENNReal.ofNNReal_finsetProd]
    by_cases h : z ∈ univ.pi fun _ => ((Finset.Icc 1 (m : ℤ) : Finset ℤ) : Set ℤ)
    · rw [indicator_of_mem h, Finset.prod_congr rfl (g := fun _ => (1 / (m + 1) : ℝ≥0)) fun j _ => by
        rw [inner, if_pos (by simpa using h j trivial)]]
      simp
    · rw [indicator_of_notMem h]
      obtain ⟨j, hj⟩ : ∃ j, ¬(1 ≤ z j ∧ z j ≤ m) := by
        by_contra hn
        exact h fun j _ => by simpa using not_not.1 (not_exists.1 hn j)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [inner, if_neg hj, zero_div]), ENNReal.coe_zero]
  rw [value, e, lintegral_indicator_const (Set.to_countable _).measurableSet, Measure.pi_pi]
  simp only [Measure.count_apply_finset, Int.card_Icc, show ((m : ℤ) + 1 - 1).toNat = m by omega, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← mul_pow]
  congr 2; ring

end LowerBounds.Reject.AnyLaw.Witness
