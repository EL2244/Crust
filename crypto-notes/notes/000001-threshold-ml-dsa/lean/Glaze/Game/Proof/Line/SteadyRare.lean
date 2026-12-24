import Glaze.Game.Proof.Line.Plan
/-! # The reals rarely miss what the chain asks -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Function (update)
open Twist (axis)
namespace Rarely

theorem half_le_keep : ∀ t : Fin 257, 1 / 2 ≤ Twist.keepLo (256 - t) := by decide +kernel

/-- The rule on norms keeps at least one half. -/
theorem long_le (t : Fin 257) : long t ≤ (2 : ℝ≥0∞) • Pairs.normal := by
  have := (Twist.wordLaw.2.2.2.2 t).1
  rw [Pairs.long_eq, ProbabilityTheory.cond]
  refine Measure.le_iff'.2 fun s => ?_
  rw [Measure.smul_apply, Measure.smul_apply]
  refine mul_le_mul' ?_ (Measure.restrict_le_self s)
  rw [Pairs.map_reals.measure_preimage (Pairs.measurableSet_wide t).nullMeasurableSet, Pairs.even_wide, ENNReal.inv_le_iff_inv_le]
  refine le_trans ?_ (measure_mono_ae (Pairs.kept_wide t))
  have h := (Twist.chances Twist.wordLaw Twist.idealLaw (Twist.rule_of Twist.pairErr) t).1
  have k := (Rat.cast_le (K := ℝ)).2 (half_le_keep t)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (k.trans h))
  norm_num

theorem gauss_small (δ : ℝ) : gaussianReal 0 1 {x | |x| < δ} ≤ .ofReal δ := by
  have b (x : ℝ) : gaussianPDF 0 1 x ≤ 2⁻¹ := by
    rw [gaussianPDF, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos, gaussianPDFReal]
    refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)).trans ?_)
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    · exact inv_anti₀ two_pos (le_sqrt_of_sq_le (by have := two_le_pi; push_cast; linarith))
  have e : {x : ℝ | |x| < δ} = Set.Ioo (-δ) δ := Set.ext fun x => by simp [abs_lt]
  rw [gaussianReal_apply 0 one_ne_zero, e]
  refine (lintegral_mono b).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem ofReal_half (n : ℕ) : ENNReal.ofReal (2⁻¹ ^ n) = 2⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem pi_small {n : ℕ} (i : Fin n) : Measure.pi (fun _ : Fin n => gaussianReal 0 1) {g | |g i| < 2⁻¹ ^ 240} ≤ 2⁻¹ ^ 240 := by
  have m : MeasurableSet {x : ℝ | |x| < 2⁻¹ ^ 240} := measurableSet_lt (by fun_prop) measurable_const
  have := (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).measure_preimage m.nullMeasurableSet
  exact this.trans_le ((gauss_small _).trans_eq (ofReal_half 240))

theorem small_of {z g : Vec 257} {Q : Vec 257 ≃ₗᵢ[ℝ] Vec 257} {i j : Fin 257} (hQ : Q (direction z) = axis i) (ij : j ≠ i) (h : ¬ Off z g) :
    |Q g j| < 2⁻¹ ^ 240 := by
  refine lt_of_le_of_lt ?_ (not_le.1 h)
  rw [← Q.norm_map, map_sub, map_smul, hQ]
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ j)
  simp [ij]

theorem rare_off {k : Vec 257} (hk : k ≠ 0) : stdGaussian (Vec 257) {g | ¬ Off k g} ≤ 2⁻¹ ^ 240 := by
  obtain ⟨Q, -, hQ⟩ := Orbit.exists_pins (S := ∅) (x := direction k) (x' := axis 0) (by simp [Orbit.norm_direction hk]) (by simp)
  have ms : MeasurableSet {g : Vec 257 | |g 1| < 2⁻¹ ^ 240} := measurableSet_lt (by fun_prop) measurable_const
  have m : MeasurePreserving Q (stdGaussian (Vec 257)) (stdGaussian (Vec 257)) := ⟨Q.continuous.measurable, stdGaussian_map Q⟩
  refine (measure_mono fun g h => small_of hQ (j := 1) (by decide) h).trans ((m.measure_preimage ms.nullMeasurableSet).trans_le ?_)
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) ms]
  exact pi_small 1

theorem rare_off_long {t : Fin 257} (ht : t ≠ Fin.last 256) {z : Vec 257} (hz : Orbit.Late t z) (h0 : z ≠ 0) :
    long t {g | ¬ Off z (placed t g)} ≤ 2 * 2⁻¹ ^ 240 := by
  obtain ⟨Q, hQ, e⟩ := Orbit.exists_pins (S := Orbit.lowAxes t) (x := direction z) (x' := axis t) (by simp [Orbit.norm_direction h0])
    fun s ⟨i, hi, e⟩ => by rw [e, Orbit.inner_axis, Orbit.inner_axis, direction, hz.smul _ i hi]; simp [hi.ne]
  have ms : MeasurableSet {g : Normals | |g 1| < 2⁻¹ ^ 240} := measurableSet_lt (by fun_prop) measurable_const
  have l : t.val + (1 : Fin 258).val < 257 := by have := Fin.val_lt_last ht; simp; omega
  refine (measure_mono fun g h => ?_).trans
    (((behind'.turn t Q (Orbit.pins_iff.1 hQ)).measure_preimage ms.nullMeasurableSet).trans_le ((long_le t _).trans ?_))
  · have := small_of e (j := ⟨_, l⟩) (Fin.ne_of_val_ne (by simp)) h
    show |Heavy.fill t (Q (placed t g)) g 1| < _
    rwa [Heavy.fill, dif_pos l]
  · exact mul_le_mul_right (pi_small 1) _

theorem pi_le_of_update {ι X : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [Inhabited X] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ι) {S : Set (ι → X)} (hS : MeasurableSet S) {ε : ℝ≥0∞}
    (h : ∀ g, μ t {x | update g t x ∈ S} ≤ ε) : Measure.pi μ S ≤ ε := by
  rw [← lintegral_indicator_one hS, lintegral_eq_lmarginal_univ default, lmarginal_erase' _ (measurable_one.indicator hS) (mem_univ t)]
  refine (lmarginal_mono (g := fun _ => ε) (fun g => ?_) _).trans ?_
  · exact (lintegral_indicator_one (measurable_update g hS)).trans_le (h g)
  · simp [lmarginal]

variable (a : Vec 257)
theorem peeled_update (z : Vec 257) (g : Fin 257 → Normals) (t : Fin 257) (x : Normals) :
    ∀ n ≤ t.val, peeled a z (update g t x) n = peeled a z g n
  | 0, _ => rfl
  | n + 1, h => by
    have : Fin.ofNat 257 n ≠ t := Fin.ne_of_val_ne (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    simp only [peeled, peeled_update z g t x n (by omega), Function.update_of_ne this]

theorem measurable_mirror (t : Fin 257) : Measurable (Twist.mirrorOf t) := by
  have mi := (Twist.idealLaw t).1
  have mp : MeasurableSet {w | Twist.Plus t w} := Twist.measurable_words (MeasurableSet.of_discrete (s := {w | 0 ≤ Spec.vector t w t}))
  exact mi.add ((Measurable.ite mp mi.norm mi.norm.neg).smul_const _)

theorem measurable_peeled : ∀ n ≤ 257, Measurable fun p : Vec 257 × (Fin 257 → Normals) => peeled a p.1 p.2 n
  | 0, _ => measurable_fst
  | n + 1, h => by
    have e (p : Vec 257 × (Fin 257 → Normals)) := Unwind.peeled_succ a p.1 p.2 ⟨n, h⟩
    simp only at e
    simp only [e]
    exact Twist.measurable_house.comp (f := fun p : Vec 257 × (Fin 257 → Normals) => (_, peeled a p.1 p.2 n))
      (((measurable_mirror _).comp (behind'.meas.comp ((measurable_pi_apply _).comp (extends' a).1))).prodMk (measurable_peeled n (by omega)))

theorem measurableSet_off : MeasurableSet {p : Vec 257 × Vec 257 | Off p.1 p.2} := by
  unfold Off direction; exact measurableSet_le measurable_const (by fun_prop)

/-- Vector t lies near the line that it is turned to. -/
def nearLine (t : Fin 257) : Set (Vec 257 × (Fin 257 → Normals)) :=
  {p | t ≠ Fin.last 256 ∧ onward (peeled a p.1 p.2 t) t ≠ 0 ∧ ¬ Off (onward (peeled a p.1 p.2 t) t) (placed t (p.2 t))}

theorem measurableSet_nearLine (t : Fin 257) : MeasurableSet (nearLine a t) := by
  have m : Measurable fun p : Vec 257 × (Fin 257 → Normals) => onward (peeled a p.1 p.2 t) t :=
    Orbit.measurable_tailOf.comp (measurable_peeled a t t.2.le)
  exact (MeasurableSet.const _).inter ((measurableSet_eq_fun m measurable_const).compl.inter
    ((m.prodMk (Orbit.measurable_placed.comp ((measurable_pi_apply t).comp measurable_snd))) measurableSet_off).compl)

theorem rare_nearLine (z : Vec 257) (t : Fin 257) : Measure.pi long (Prod.mk z ⁻¹' nearLine a t) ≤ 2 * 2⁻¹ ^ 240 := by
  refine pi_le_of_update long t (measurable_prodMk_left (measurableSet_nearLine a t)) fun g => ?_
  simp only [Set.mem_preimage, nearLine, Set.mem_ofPred_eq, peeled_update a z g t _ t le_rfl, Function.update_self]
  by_cases ht : t = Fin.last 256
  · simp [ht]
  by_cases h0 : onward (peeled a z g t) t = 0
  · simp [h0]
  exact (measure_mono fun x h => h.2.2).trans (rare_off_long ht (Orbit.late_tailOf _) h0)

theorem rare_frail (h : RobustRare) {k : Vec 257} (hk : k ≠ 0) (t : Fin 257) :
    (shape.prod ((stdGaussian (Vec 257)).prod (Measure.pi long))) {p | ¬ Robust (allAimed a (‖a‖ • toward k p.1.2 p.2.1) p.2.2 t)} ≤ 2⁻¹ ^ 438 := by
  have m : MeasurableSet {q : (Fin 257 → Normals) × ℝ | ¬ Robust (q.1 t)} :=
    ((measurable_pi_apply (X := fun _ => Normals) t).comp measurable_fst) h.1.compl
  have e := Turned.lintegral_aimed k a hk (measurable_one.indicator m)
  have mA : Measurable fun p : ℝ × Vec 257 × (Fin 257 → Normals) => allAimed a (‖a‖ • toward k p.1 p.2.1) p.2.2 t :=
    (measurable_pi_apply t).comp ((extends' a).1.comp
      ((((Turned.measurable_toward k).comp (measurable_fst.prodMk measurable_snd.fst)).const_smul ‖a‖).prodMk measurable_snd.snd))
  have e1 := lintegral_indicator_one (μ := (projLaw 256 1).prod ((stdGaussian (Vec 257)).prod (Measure.pi long))) (mA h.1.compl)
  have e2 := lintegral_indicator_one (μ := Measure.pi long) (measurable_pi_apply (X := fun _ => Normals) t h.1.compl)
  have e3 := (measurePreserving_eval long t).measure_preimage h.1.compl.nullMeasurableSet
  have e4 := ((measurePreserving_snd (μ := Glaze.unif Turned.Shifts) (ν := projLaw 256 1)).prod
    (MeasurePreserving.id ((stdGaussian (Vec 257)).prod (Measure.pi long)))).measure_preimage (mA h.1.compl).nullMeasurableSet
  exact (e4.trans (e1.symm.trans (e.trans (e2.trans e3)))).trans_le (h.2 t)

theorem prod_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [SFinite ν]
    {S : Set (X × Y)} (hS : MeasurableSet S) {ε : ℝ≥0∞} (h : ∀ x, ν (Prod.mk x ⁻¹' S) ≤ ε) : μ.prod ν S ≤ ε := by
  rw [Measure.prod_apply hS]
  exact (lintegral_mono h).trans_eq (by simp)
end Rarely
open Rarely

theorem steadyRare (tilt : TiltBounded) (robust : RobustRare) : SteadyRare := fun ρ c σ t x h => by
  have hk := Turned.key_ne_zero c x h.row h.side
  have := isProbabilityMeasure_tilted (Turned.integrable_bound ρ c σ t x)
  have le := tilt ρ c σ t x h
  generalize shape.tilted (fun y => t * bound ρ c σ x y) = τ at *
  generalize padded ρ c σ x = k at *
  generalize dir x = a
  have mz : Measurable fun p : (Turned.Shifts × ℝ) × Vec 257 × (Fin 257 → Normals) => (‖a‖ • toward k p.1.2 p.2.1, p.2.2) :=
    (((Turned.measurable_toward k).comp (measurable_fst.snd.prodMk measurable_snd.fst)).const_smul ‖a‖).prodMk measurable_snd.snd
  have A : (τ.prod ((stdGaussian (Vec 257)).prod (Measure.pi long))) {p | ¬ Off k p.2.1} ≤ 2⁻¹ ^ 240 :=
    ((measurePreserving_fst.comp measurePreserving_snd).measure_preimage
      (measurable_prodMk_left measurableSet_off).compl.nullMeasurableSet).trans_le (rare_off hk)
  have B (t : Fin 257) : (τ.prod ((stdGaussian (Vec 257)).prod (Measure.pi long)))
      {p | ¬ Robust (allAimed a (‖a‖ • toward k p.1.2 p.2.1) p.2.2 t)} ≤ 2 ^ 140 * 2⁻¹ ^ 438 := by
    have m := ((measurable_pi_apply t).comp ((extends' a).1.comp mz)) robust.1.compl
    refine (Measure.prod_apply m).trans_le ((lintegral_mono' le le_rfl).trans ?_)
    rw [lintegral_smul_measure, ← Measure.prod_apply m]
    exact mul_le_mul_right (rare_frail a robust hk t) _
  have C (t : Fin 257) : (τ.prod ((stdGaussian (Vec 257)).prod (Measure.pi long)))
      {p | (‖a‖ • toward k p.1.2 p.2.1, p.2.2) ∈ nearLine a t} ≤ 2 * 2⁻¹ ^ 240 :=
    prod_le (mz (measurableSet_nearLine a t)) fun y => prod_le (measurable_prodMk_left (mz (measurableSet_nearLine a t))) fun g =>
      rare_nearLine a (‖a‖ • toward k y.2 g) t
  refine (measure_mono (t := {p | ¬ Off k p.2.1} ∪ ⋃ t, {p | ¬ Robust (allAimed a (‖a‖ • toward k p.1.2 p.2.1) p.2.2 t)} ∪
    {p | (‖a‖ • toward k p.1.2 p.2.1, p.2.2) ∈ nearLine a t}) fun p hp => ?_).trans ((measure_union_le ..).trans ?_)
  · by_contra n
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, nearLine, not_or, not_exists, not_and, not_not] at n
    exact hp ⟨n.1, n.2⟩
  refine (add_le_add A ((measure_iUnion_fintype_le ..).trans (sum_le_card_nsmul _ _ _ fun t _ =>
    (measure_union_le ..).trans (add_le_add (B t) (C t))))).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]
  norm_num

end Glaze.Game.Line
