import LowerBounds.Reject.AnyLaw.Covariance.Witness.Local
import LowerBounds.Reject.AnyLaw.Covariance.Witness.Spread
import LowerBounds.Reject.Checked.Proof.Joint
/-! # Pieces that are uniform on a box

Each piece is uniform on a box of half-widths 24,800 and 4,900, a fifth of the reference widths. A party keeps its state
if its shift is short and its response lies in an inner box. For up to 25 parties this test meets every premise of the
counts on free and on checked inputs, and it passes with a positive chance. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec hell negacyclic width65)
open scoped ENNReal NNReal

/-- The vectors whose coefficients on polynomial `r` are at most `w r` in size. -/
def box (w : Fin 11 → ℝ) : Set (Vec 11 256) := univ.pi fun rk => Icc (-w rk.1) (w rk.1)

theorem measurableSet_box (w : Fin 11 → ℝ) : MeasurableSet (box w) := MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- The uniform density on an interval of half-width `w`. -/
def flatOne (w : ℝ) : ℝ → ℝ := (Icc (-w) w).indicator fun _ => 1 / (2 * w)

/-- The uniform distribution on that interval. -/
def flatDist (w : ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (flatOne w x)

theorem measurable_flatOne (w : ℝ) : Measurable (flatOne w) := measurable_const.indicator measurableSet_Icc

theorem flatOne_nonneg {w : ℝ} (hw : 0 < w) (x : ℝ) : 0 ≤ flatOne w x := indicator_nonneg (fun _ _ => by positivity) x

theorem prob_flatDist {w : ℝ} (hw : 0 < w) : IsProbabilityMeasure (flatDist w) := ⟨by
  have e : (fun x => ENNReal.ofReal (flatOne w x)) = (Icc (-w) w).indicator fun _ => ENNReal.ofReal (1 / (2 * w)) := by
    funext x; by_cases h : x ∈ Icc (-w) w <;> simp [flatOne, h]
  rw [flatDist, withDensity_apply _ .univ, Measure.restrict_univ, e, lintegral_indicator_const measurableSet_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), show 1 / (2 * w) * (w - -w) = 1 by field_simp; ring,
    ENNReal.ofReal_one]⟩

theorem ae_flatDist (w : ℝ) : ∀ᵐ x ∂flatDist w, id x ∈ Icc (-w) w := by
  rw [flatDist, ae_withDensity_iff (measurable_flatOne w).ennreal_ofReal]
  exact ae_of_all _ fun x hx => by_contra fun h => hx (by simp [flatOne, show x ∉ Icc (-w) w from h])

/-- The half-widths of the box. -/
def half : Fin 11 → ℝ := blocks 24800 4900

/-- The bounds on the shift. -/
def margin : Fin 11 → ℝ := blocks 500 120

theorem half_pos (r : Fin 11) : 0 < half r := by unfold half blocks; split_ifs <;> norm_num

/-- Parties with pieces uniform on the box and key parts at the hard pair `(1.41, 6.3)`. -/
def boxParties (T : ℕ) {D : Type} [MeasurableSpace D] (data : Measure D) (c : D → Fin 256 → ℤ) :
    Parties T D (Vec 11 256) (Vec 11 256) where
  vol := volume
  data := data
  key _ := keyDist 256 (blocks 6.3 1.41)
  shift d := mul (negacyclic (c d))
  piece _ _ y := (∏ rk, flatOne (half rk.1) (y rk)).toNNReal
  keep _ _ := 1
  cap _ _ := 1

variable {T : ℕ} {D : Type} [MeasurableSpace D] {data : Measure D} {c : D → Fin 256 → ℤ}

theorem pieceDist_box (j : Fin T) (d : D) :
    (boxParties T data c).pieceDist j d = Measure.pi fun rk : Fin 11 × Fin 256 => flatDist (half rk.1) :=
  have := fun r => prob_flatDist (half_pos r)
  (Checked.pi_withDensity (fun rk : Fin 11 × Fin 256 => flatDist (half rk.1)) (f := fun rk => flatOne (half rk.1))
    (fun _ => (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
    (fun _ => flatOne_nonneg (half_pos _)) fun _ => rfl).symm

theorem measurable_shift (hm : Measurable c) : Measurable fun p : D × Vec 11 256 => mul (negacyclic (c p.1)) p.2 := by
  refine Measurable.of_eval fun rk => Finset.measurable_sum _ fun k _ =>
    Measurable.mul ?_ ((measurable_pi_apply _).comp measurable_snd)
  have h : Measurable fun p : D × Vec 11 256 => (c p.1 (rk.2 - k) : ℝ) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply _).comp (hm.comp measurable_fst))
  simp only [negacyclic]
  split_ifs
  exacts [h, h.neg]

theorem measurable_boxDensity : Measurable fun y : Vec 11 256 => (∏ rk, flatOne (half rk.1) (y rk)).toNNReal :=
  (Finset.measurable_prod _ fun rk _ => (measurable_flatOne _).comp (measurable_pi_apply rk)).real_toNNReal

theorem ok_box [IsProbabilityMeasure data] (hm : Measurable c) : (boxParties T data c).Ok := by
  have := fun r => prob_flatDist (half_pos r)
  refine ⟨⟨inferInstanceAs (SigmaFinite (volume : Measure (Vec 11 256))),
    inferInstanceAs ((volume : Measure (Vec 11 256)).IsAddRightInvariant)⟩, inferInstanceAs (IsProbabilityMeasure data),
    fun j => by simp only [boxParties, keyDist]; infer_instance, fun j => ⟨measurable_boxDensity.comp measurable_snd,
      fun d => ?_⟩, measurable_shift hm, measurable_const, measurable_const, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  have e1 := congrArg (· Set.univ) (pieceDist_box (data := data) (c := c) j d)
  simpa [Parties.pieceDist] using e1

theorem equal_box (hT : 0 < T) (hT' : T ≤ 25) (j : Fin T) (d : D) : Equal T ((boxParties T data c).pieceDist j d) := by
  have := fun r => prob_flatDist (half_pos r)
  rw [pieceDist_box]
  refine equal_pi _ (fun _ => memLp_of_bounded (ae_flatDist _) aestronglyMeasurable_id 2) fun i =>
    (variance_le_sq_of_bounded (ae_flatDist _) aemeasurable_id).trans ?_
  have t0 : (0 : ℝ) < T := by exact_mod_cast hT
  have t1 : (T : ℝ) ≤ 25 := by exact_mod_cast hT'
  rw [le_div_iff₀ t0]
  unfold half blocks width65; split_ifs <;> linarith

theorem two_tails {v : ℝ≥0} {m t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 v (Icc (-m) m)ᶜ ≤ ENNReal.ofReal (2 * exp (-t * m + v * t ^ 2 / 2)) := by
  have h1 : (gaussianReal 0 v).real {x | m ≤ id x} ≤ exp (-t * m + v * t ^ 2 / 2) := by
    have := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) m ht (integrable_exp_mul_gaussianReal t)
    rwa [mgf_id_gaussianReal, ← exp_add, zero_mul, zero_add] at this
  have h2 : gaussianReal 0 v (Ici m) ≤ ENNReal.ofReal (exp (-t * m + v * t ^ 2 / 2)) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).2 h1
  have h3 : gaussianReal 0 v (Iic (-m)) = gaussianReal 0 v (Ici m) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg, Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  refine (measure_mono (t := Iic (-m) ∪ Ici m) fun x hx => ?_).trans ((measure_union_le _ _).trans ?_)
  · simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    exact hx.imp le_of_lt le_of_lt
  · rw [h3, two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; exact add_le_add h2 h2

/-- The shift leaves the small box with chance at most `2^-65`. -/
theorem shift_far {c : Fin 256 → ℤ} (hc : IsChallenge c) :
    keyDist 256 (blocks 6.3 1.41) {u | mul (negacyclic c) u ∉ box margin} ≤ ENNReal.ofReal (1 / 2 ^ 65) := by
  have one : ∀ rk : Fin 11 × Fin 256, keyDist 256 (blocks 6.3 1.41)
      {u | mul (negacyclic c) u rk ∉ Icc (-margin rk.1) (margin rk.1)} ≤ ENNReal.ofReal (1 / 2 ^ 79) := fun rk => by
    let a : Fin 11 × Fin 256 → ℝ := fun i => if i.1 = rk.1 then negacyclic c rk.2 i.2 else 0
    have e1 : ∀ u : Vec 11 256, mul (negacyclic c) u rk = ∑ i, a i * u i := fun u => by
      simp [mul, a, Fintype.sum_prod_type, ite_mul]
    have e2 : ∑ i, a i ^ 2 * ((blocks 6.3 1.41 i.1 ^ 2).toNNReal : ℝ) = 49 * blocks 6.3 1.41 rk.1 ^ 2 := by
      simp only [a, Fintype.sum_prod_type, ite_pow, ite_mul, Real.coe_toNNReal _ (sq_nonneg _)]
      rw [Finset.sum_eq_single rk.1 (fun r' _ h' => by simp [h']) (by simp)]
      simp only [if_true, ← Finset.sum_mul, Gauss.row_sq hc]
    have e3 := Gauss.map_linear (fun i : Fin 11 × Fin 256 => (blocks 6.3 1.41 i.1 ^ 2).toNNReal) a
    have e4 : keyDist 256 (blocks 6.3 1.41) {u | mul (negacyclic c) u rk ∉ Icc (-margin rk.1) (margin rk.1)} =
        gaussianReal 0 (49 * blocks 6.3 1.41 rk.1 ^ 2).toNNReal (Icc (-margin rk.1) (margin rk.1))ᶜ := by
      rw [← e2, ← e3, Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
      simp only [e1]; rfl
    rw [e4]
    refine (two_tails (t := blocks (1 / 4) (5 / 4) rk.1) (by unfold blocks; split_ifs <;> norm_num)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h64 : exp (-64 : ℝ) ≤ 1 / 2 ^ 80 := by
      rw [exp_neg, ← one_div, show (64 : ℝ) = (64 : ℕ) * 1 by norm_num, exp_nat_mul]
      refine one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (2 : ℝ) ^ 80 ≤ 2.7 ^ 64) ?_)
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 64
    refine le_trans (mul_le_mul_of_nonneg_left ((exp_le_exp.2 ?_).trans h64) zero_le_two) (by norm_num)
    rw [Real.coe_toNNReal _ (by positivity)]
    unfold margin blocks; split_ifs <;> norm_num
  refine (measure_mono (s := {u | mul (negacyclic c) u ∉ box margin}) (t := ⋃ rk : Fin 11 × Fin 256, {u | mul (negacyclic c) u rk ∉ Icc (-margin rk.1) (margin rk.1)})
    fun u (hu : mul (negacyclic c) u ∉ box margin) => mem_iUnion.2 (not_forall.1 fun h => hu fun rk _ => h rk)).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun rk _ => one rk).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact ENNReal.ofReal_le_ofReal (by simp; norm_num)

end LowerBounds.Reject.AnyLaw.Covariance
