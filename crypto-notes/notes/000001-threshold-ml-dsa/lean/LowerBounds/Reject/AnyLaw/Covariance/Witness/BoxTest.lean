import LowerBounds.Reject.AnyLaw.Covariance.Witness.Box
import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # A key-free test on pieces that are uniform on a box -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec hell negacyclic)
open scoped ENNReal NNReal

/-- The inner box. -/
def inner : Set (Vec 11 256) := box fun r => half r - margin r

/-- The value of the density on the box. -/
def height : ℝ≥0 := (∏ rk : Fin 11 × Fin 256, 1 / (2 * half rk.1)).toNNReal

/-- The simulation: the same value on the inner box. -/
def target : Vec 11 256 → ℝ≥0 := inner.indicator fun _ => height

open Classical in
/-- A party keeps its state if its shift is short and its response lies in the inner box. -/
def boxKeep {D : Type} (c : D → Fin 256 → ℤ) (d : D) (s : Vec 11 256 × Vec 11 256) : ℝ≥0 :=
  if s.2 + mul (negacyclic (c d)) s.1 ∈ inner ∧ mul (negacyclic (c d)) s.1 ∈ box margin then 1 else 0

theorem measurableSet_inner : MeasurableSet inner := measurableSet_box _

theorem measurable_target : Measurable target := measurable_const.indicator measurableSet_inner

theorem target_mass_ne : ∫⁻ z, target z ≠ 0 := by
  have e : (fun z => (target z : ℝ≥0∞)) = inner.indicator fun _ => (height : ℝ≥0∞) := by
    funext z; by_cases h : z ∈ inner <;> simp [target, h]
  rw [e, lintegral_indicator_const measurableSet_inner, inner, box, volume_pi_pi]
  refine mul_ne_zero (ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 (Finset.prod_pos fun rk _ => ?_)).ne')
    (Finset.prod_ne_zero_iff.2 fun rk _ => ?_)
  · have := half_pos rk.1; positivity
  · rw [Real.volume_Icc]
    refine (ENNReal.ofReal_pos.2 ?_).ne'
    unfold half margin blocks; split_ifs <;> norm_num

variable {T : ℕ} {D : Type} [MeasurableSpace D] {data : Measure D} {c : D → Fin 256 → ℤ}

theorem measurable_boxKeep (hm : Measurable c) : Measurable (uncurry (boxKeep c)) := by
  have h0 : Measurable fun p : D × Vec 11 256 × Vec 11 256 => (p.1, p.2.1) := measurable_fst.prodMk measurable_snd.fst
  have h := (measurable_shift hm).comp h0
  have h1 : MeasurableSet {p : D × Vec 11 256 × Vec 11 256 | p.2.2 + mul (negacyclic (c p.1)) p.2.1 ∈ inner} :=
    (measurable_snd.snd.add h) measurableSet_inner
  have h2 : MeasurableSet {p : D × Vec 11 256 × Vec 11 256 | mul (negacyclic (c p.1)) p.2.1 ∈ box margin} :=
    h (measurableSet_box _)
  exact Measurable.ite (h1.inter h2) measurable_const measurable_const

theorem measurableSet_short (c : Fin 256 → ℤ) : MeasurableSet {u | mul (negacyclic c) u ∈ box margin} :=
  have h : Measurable fun u : Vec 11 256 => mul (negacyclic c) u := by unfold mul; fun_prop
  h (measurableSet_box _)

open Classical in
/-- What a party shows on a keep: the simulation's value if its shift is short, and else nothing. -/
theorem shown_box (j : Fin T) (d : D) (u z : Vec 11 256) :
    (boxParties T data c).piece j d (z - mul (negacyclic (c d)) u) * boxKeep c d (u, z - mul (negacyclic (c d)) u) =
      if mul (negacyclic (c d)) u ∈ box margin then target z else 0 := by
  simp only [boxKeep, sub_add_cancel]
  by_cases h1 : mul (negacyclic (c d)) u ∈ box margin
  · by_cases h2 : z ∈ inner
    · rw [if_pos ⟨h2, h1⟩, if_pos h1, mul_one, target, indicator_of_mem h2]
      refine congrArg Real.toNNReal (Finset.prod_congr rfl fun rk _ => indicator_of_mem ?_ _)
      have a1 := h1 rk trivial
      have a2 := h2 rk trivial
      simp only [mem_Icc, Pi.sub_apply] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · simp [h1, h2, target]
  · simp [h1]

theorem keep_box [IsProbabilityMeasure data] (hm : Measurable c) (j : Fin T) (d : D) :
    ∫⁻ s, boxKeep c d s ∂(boxParties T data c).stateDist j d =
      (∫⁻ z, target z) * keyDist 256 (blocks 6.3 1.41) {u | mul (negacyclic (c d)) u ∈ box margin} := by
  classical
  have hk := ((measurable_boxKeep hm).of_uncurry_left (x := d)).coe_nnreal_ennreal
  have hs := measurableSet_short (c d)
  have : SFinite ((boxParties T data c).pieceDist j d) := by rw [pieceDist_box]; have := fun r => prob_flatDist (half_pos r); infer_instance
  rw [Parties.stateDist, lintegral_prod _ hk.aemeasurable, ← lintegral_indicator_const hs]
  refine lintegral_congr fun u => ?_
  refine (lintegral_withDensity_eq_lintegral_mul volume measurable_boxDensity.coe_nnreal_ennreal
    (hk.comp measurable_prodMk_left)).trans ?_
  rw [← lintegral_sub_right_eq_self _ (mul (negacyclic (c d)) u)]
  refine (lintegral_congr fun z => (ENNReal.coe_mul _ _).symm.trans (congrArg _ (shown_box (data := data) j d u z))).trans ?_
  by_cases h : mul (negacyclic (c d)) u ∈ box margin <;> simp [h]

theorem error_box (j : Fin T) (d : D) :
    ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell ((boxParties T data c).density j d (fun s => boxKeep c d s) u z) (target z))
      ∂(boxParties T data c).vol ∂(boxParties T data c).key j =
      (∫⁻ z, target z) * keyDist 256 (blocks 6.3 1.41) {u | mul (negacyclic (c d)) u ∉ box margin} := by
  classical
  have hs : MeasurableSet {u | mul (negacyclic (c d)) u ∉ box margin} := (measurableSet_short (c d)).compl
  rw [← lintegral_indicator_const hs]
  refine lintegral_congr fun u => ?_
  have e : ∀ z, (boxParties T data c).density j d (fun s => boxKeep c d s) u z =
      ((if mul (negacyclic (c d)) u ∈ box margin then target z else 0 : ℝ≥0) : ℝ) := fun z =>
    (NNReal.coe_mul _ _).symm.trans (congrArg _ (shown_box j d u z))
  simp only [e]
  by_cases h : mul (negacyclic (c d)) u ∈ box margin <;> simp [h, hell, boxParties]

theorem short_often {c : Fin 256 → ℤ} (hc : IsChallenge c) :
    ENNReal.ofReal (1 / 2) ≤ keyDist 256 (blocks 6.3 1.41) {u | mul (negacyclic c) u ∈ box margin} := by
  have : IsProbabilityMeasure (keyDist 256 (blocks 6.3 1.41)) := by unfold keyDist; infer_instance
  have hs : MeasurableSet {u | mul (negacyclic c) u ∉ box margin} := (measurableSet_short c).compl
  have e := prob_compl_eq_one_sub (μ := keyDist 256 (blocks 6.3 1.41)) hs
  simp only [compl_ofPred, not_not] at e
  rw [e]
  refine le_trans ?_ (tsub_le_tsub_left (shift_far hc) 1)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The test on boxes. -/
def boxTest (T : ℕ) (data : Measure D) (c : D → Fin 256 → ℤ) : Test T D (Vec 11 256) (Vec 11 256) :=
  localTest (boxParties T data c) fun _ => boxKeep c

theorem keyFree_box [IsProbabilityMeasure data] (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    (boxTest T data c).KeyFree (1 / 2 ^ 64) := by
  refine keyFree_localTest (ok_box hm) (fun _ _ => rfl) (fun _ => measurable_boxKeep hm) (g := fun _ _ => target)
    (fun _ => measurable_target.comp measurable_snd) fun j d => ?_
  rw [error_box, keep_box hm, mul_left_comm]
  refine mul_le_mul_right ((shift_far (hc d)).trans (le_trans (le_of_eq ?_) (mul_le_mul_right (short_often (hc d)) _))) _
  rw [← ENNReal.ofReal_mul (by positivity)]; norm_num

theorem pass_box [IsProbabilityMeasure data] (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    0 < (boxTest T data c).passHonest := by
  have h2 := le_pass_localTest (T := T) (ok_box (data := data) hm) (fun _ _ => rfl) (k := fun _ => boxKeep c)
    (fun _ => measurable_boxKeep hm) (a := (∫⁻ z, target z) * ENNReal.ofReal (1 / 2)) fun j d => by
      rw [keep_box hm]; exact mul_le_mul_right (short_often (hc d)) _
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 (pow_ne_zero _ (mul_ne_zero target_mass_ne (by simp)))) h2

/-- For up to 25 parties and any distribution of ML-DSA-65 challenges, a test on pieces that are uniform on a box meets
every premise of the counts on free and on checked inputs, and passes with a positive chance. -/
theorem witness_box (T : ℕ) (hT : 0 < T) (hT' : T ≤ 25) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Test T D (Vec 11 256) (Vec 11 256), M.data = data ∧
      (∀ j d, M.pieceDist j d = Measure.pi fun rk => flatDist (blocks 24800 4900 rk.1)) ∧ M.Ok ∧
      Mldsa65 M.toParties (fun d => negacyclic (c d)) ∧ Narrow M.toParties ∧
      FixedSplit M.toParties (fun d => negacyclic (c d)) ∧ M.KeyFree (1 / 2 ^ 64) ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧
      0 < M.passHonest := by
  have h0 := ok_box (T := T) (data := data) hm
  have h1 := keyFree_box (T := T) (data := data) hm hc
  have h3 := equal_box (data := data) (c := c) hT hT'
  have h4 : ∀ d s, boxKeep c d s ≤ 1 := fun d s => by unfold boxKeep; split_ifs <;> simp
  refine ⟨boxTest T data c, rfl, fun j d => pieceDist_box j d, ?_, ⟨rfl, fun d => ⟨challengeOk_negacyclic (hc d), rfl⟩,
    fun _ => ⟨6.3, 1.41, by norm_num, by norm_num, Gauss.hard_vertex, rfl⟩⟩, ?_, ?_, h1, ?_, pass_box hm hc⟩
  · exact ok_localTest h0 (fun _ => measurable_boxKeep hm) fun _ => h4
  · exact narrow_of_equal h3
  · exact fixedSplit_of_equal (fun d => challengeOk_negacyclic (hc d)) h3
  · exact checked_of_free (M := boxTest T data c) h0 h1

end LowerBounds.Reject.AnyLaw.Covariance
