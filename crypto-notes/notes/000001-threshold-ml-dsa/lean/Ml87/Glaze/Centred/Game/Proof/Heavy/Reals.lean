import Ml87.Glaze.Centred.Game.Proof.Heavy.Plan
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Reals` at the constants of ML-DSA-87.
/-! # The reals behind normal values -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

namespace Pairs
/-- The two reals behind a pair of values. -/
def back (p : ℝ × ℝ) : ℝ × ℝ := (exp (-(p.1 ^ 2 + p.2 ^ 2) / 2), Int.fract (Complex.arg ⟨p.1, p.2⟩ / (2 * π)))
/-- Independent normal values. -/
def normal : Measure Normals := Measure.pi fun _ => gaussianReal 0 1
/-- Independent uniform reals. -/
def even : Measure Twist.Reals := Measure.pi fun _ => Twist.unit
instance : IsProbabilityMeasure normal := by unfold normal; infer_instance
instance : IsProbabilityMeasure even := by unfold even; infer_instance

theorem measurable_back : Measurable back := by
  have m : Measurable fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := Complex.measurableEquivRealProd.symm.measurable
  exact (by fun_prop : Measurable fun p : ℝ × ℝ => exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)).prodMk
    ((Complex.measurable_arg.comp m).div_const _).fract

theorem reals_eq (g : Normals) (j : Fin 129) : reals g j = back (g ⟨2 * j, by omega⟩, g ⟨2 * j + 1, by omega⟩) := rfl

theorem measurable_reals : Measurable reals := Measurable.of_eval fun j => by
  simp only [reals_eq]
  exact measurable_back.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem normals_back (p : ℝ × ℝ) : Twist.normals (back p) = p := by
  have r : Twist.ray (back p) = ‖(⟨p.1, p.2⟩ : ℂ)‖ := by
    rw [Twist.ray, back, log_exp, Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have a : ∀ x : ℝ, 2 * π * Int.fract (x / (2 * π)) = x - ⌊x / (2 * π)⌋ * (2 * π) := fun x => by
    have := pi_pos
    rw [Int.fract]; field_simp
  rw [Twist.normals, r]
  simp only [back, a, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

theorem back_normals {u : ℝ × ℝ} (h : u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) (b : 0 < u.1) : back (Twist.normals u) = u := by
  have l := log_neg b h.1.2
  have r : 0 < Twist.ray u := sqrt_pos.2 (by linarith)
  have p := pi_pos
  refine Prod.ext ?_ ?_
  · have s : Twist.ray u ^ 2 = -2 * log u.1 := sq_sqrt (by linarith)
    have : -((Twist.ray u * cos (2 * π * u.2)) ^ 2 + (Twist.ray u * sin (2 * π * u.2)) ^ 2) / 2 = log u.1 := by
      linear_combination (-1 / 2) * s - Twist.ray u ^ 2 / 2 * cos_sq_add_sin_sq (2 * π * u.2)
    exact (congrArg exp this).trans (exp_log b)
  · have e : (⟨Twist.ray u * cos (2 * π * u.2), Twist.ray u * sin (2 * π * u.2)⟩ : ℂ) =
        Twist.ray u * (Complex.cos (2 * π * u.2 : ℝ) + Complex.sin (2 * π * u.2 : ℝ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      generalize cos (2 * π * u.2) = c
      generalize sin (2 * π * u.2) = s
      refine Complex.ext ?_ ?_ <;> simp
    have a := Complex.arg_mul_cos_add_sin_mul_I_sub r (2 * π * u.2)
    rw [← e, sub_eq_iff_eq_add'] at a
    show Int.fract (Complex.arg ⟨Twist.ray u * cos (2 * π * u.2), Twist.ray u * sin (2 * π * u.2)⟩ / (2 * π)) = u.2
    rw [a, ← mul_add, mul_div_cancel_left₀ _ (by positivity), Int.fract_add_intCast, Int.fract_eq_self.2 h.2]

theorem map_coords : even.map (fun w (k : Fin 258) => Twist.coord w k) = normal := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  let S (k : ℕ) : Set ℝ := if h : k < 258 then s ⟨k, h⟩ else Set.univ
  have mS : ∀ k, MeasurableSet (S k) := fun k => by unfold S; split_ifs; exacts [hs _, .univ]
  have e : (fun w (k : Fin 258) => Twist.coord w k) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j : Fin 129 => Twist.normals ⁻¹' S (2 * j) ×ˢ S (2 * j + 1) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h j
      have a : (2 * j.val) / 2 = j := by omega
      have b : (2 * j.val + 1) / 2 = j := by omega
      constructor <;> unfold S <;> split_ifs with c
      · simpa [Twist.coord, a] using h ⟨_, c⟩
      · trivial
      · simpa [Twist.coord, b, Nat.add_mod] using h ⟨_, c⟩
      · trivial
    · intro h k
      have k2 : k.val / 2 < 129 := by omega
      obtain ⟨a, b⟩ := h ⟨_, k2⟩
      rw [Twist.coord, dif_pos k2]
      split_ifs with c
      · have : 2 * (k.val / 2) = k := by omega
        simpa only [S, this, dif_pos k.2] using a
      · have : 2 * (k.val / 2) + 1 = k := by omega
        simpa only [S, this, dif_pos k.2] using b
  have f : ∀ j : Fin 129, Twist.unit (Twist.normals ⁻¹' S (2 * j) ×ˢ S (2 * j + 1)) =
      gaussianReal 0 1 (S (2 * j)) * gaussianReal 0 1 (S (2 * j + 1)) := fun j => by
    rw [← Measure.map_apply Twist.measurable_normals ((mS _).prod (mS _)), Twist.map_normals, Measure.prod_prod]
  rw [Measure.map_apply (Measurable.of_eval fun k => Twist.measurable_coord _) (.univ_pi hs), e, even, Measure.pi_pi]
  simp only [f]
  rw [Fin.prod_univ_eq_prod_range fun j => gaussianReal 0 1 (S (2 * j)) * gaussianReal 0 1 (S (2 * j + 1)),
    Twist.prod_pairs fun k => gaussianReal 0 1 (S k), ← Fin.prod_univ_eq_prod_range fun k => gaussianReal 0 1 (S k)]
  exact prod_congr rfl fun k _ => by simp only [S, dif_pos k.2]

theorem ae_even : ∀ᵐ w ∂even, Twist.InUnit w := ae_all_iff.2 fun j =>
  (measurePreserving_eval (fun _ : Fin 129 => Twist.unit) j).quasiMeasurePreserving.ae Twist.ae_unit

theorem map_reals : MeasurePreserving reals normal even := by
  refine ⟨measurable_reals, ?_⟩
  have z : ∀ᵐ u ∂Twist.unit, u.1 ≠ 0 :=
    (measurePreserving_fst (μ := volume.restrict (Set.Ico (0 : ℝ) 1))).quasiMeasurePreserving.ae (Measure.ae_ne _ 0)
  have z' : ∀ᵐ w ∂even, ∀ j, (w j).1 ≠ 0 := ae_all_iff.2 fun j =>
    (measurePreserving_eval (fun _ : Fin 129 => Twist.unit) j).quasiMeasurePreserving.ae z
  rw [← map_coords, Measure.map_map measurable_reals (Measurable.of_eval fun k => Twist.measurable_coord _)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_even, z'] with w h h'
  funext j
  have a : (2 * j.val) / 2 = j := by omega
  have b : (2 * j.val + 1) / 2 = j := by omega
  refine Eq.trans (congrArg back (?_ : (Twist.coord w (2 * j), Twist.coord w (2 * j + 1)) = _))
    (back_normals (h j) ((h j).1.1.lt_of_ne' (h' j)))
  simp [Twist.coord, a, b, Nat.add_mod]

theorem ideal_reals (t : Fin 257) (g : Normals) : Twist.ideal t (reals g) = placed t g := by
  ext i
  simp only [Twist.ideal, placed]
  have n : ∀ j, Twist.normals (reals g j) = (g ⟨2 * j, by omega⟩, g ⟨2 * j + 1, by omega⟩) := fun j => by
    rw [reals_eq, normals_back]
  split_ifs with h c
  · rw [n]; exact congrArg g (Fin.ext (by simp only []; omega))
  · rw [n]; exact congrArg g (Fin.ext (by simp only []; omega))
  · rfl

theorem long_eq (t : Fin 257) : long t = normal[|reals ⁻¹' Twist.wide t] :=
  congrArg (normal[|·]) (Set.ext fun g => by rw [Set.mem_preimage, Twist.wide, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ideal_reals]; rfl)

theorem measurableSet_wide (t : Fin 257) : MeasurableSet (Twist.wide t) :=
  measurableSet_le measurable_const (Twist.idealLaw t).1.norm

/-- The rule on norms reads no pair at which the two distributions differ. -/
theorem even_wide (t : Fin 257) : even (Twist.wide t) = Twist.base t (Twist.wide t) := by
  let f (j : Fin 129) (u : ℝ × ℝ) : ℝ × ℝ := if 2 * j.val < Twist.len t then u else 0
  have m : ∀ j, Measurable (f j) := fun j => by unfold f; split_ifs; exacts [measurable_id, measurable_const]
  have m' : Measurable fun (w : Twist.Reals) j => f j (w j) := Measurable.of_eval fun j => (m j).comp (measurable_pi_apply j)
  have e : (fun (w : Twist.Reals) j => f j (w j)) ⁻¹' Twist.wide t = Twist.wide t := Set.ext fun w => by
    have : Twist.ideal t (fun j => f j (w j)) = Twist.ideal t w := by
      ext i
      simp only [Twist.ideal, f]
      by_cases h : t ≤ i
      · have : t.val ≤ i.val := h
        rw [if_pos h, if_pos h, if_pos (show 2 * ((i.val - t) / 2) < Twist.len t by unfold Twist.len; omega)]
      · rw [if_neg h, if_neg h]
    rw [Set.mem_preimage, Twist.wide, Set.mem_ofPred_eq, Set.mem_ofPred_eq, this]
  have := fun j => (Measure.isProbabilityMeasure_map_iff (μ := Twist.unit) (m j).aemeasurable).2 inferInstance
  have := fun j => (Measure.isProbabilityMeasure_map_iff (μ := Twist.part t j) (m j).aemeasurable).2 inferInstance
  rw [← e, ← Measure.map_apply m' (measurableSet_wide t), ← Measure.map_apply m' (measurableSet_wide t), even, Twist.base_eq,
    Measure.pi_map_pi fun j => (m j).aemeasurable, Measure.pi_map_pi fun j => (m j).aemeasurable]
  congr 2
  funext j
  by_cases h : 2 * j.val < Twist.len t
  · rw [Twist.part, if_pos h]
  · simp only [f, if_neg h, Measure.map_const, measure_univ]

theorem kept_wide (t : Fin 257) : Twist.keptSet t ≤ᵐ[Twist.base t] Twist.wide t :=
  (Twist.ae_inUnit t).mono fun w hw a => (Twist.rule_of Twist.pairErr t w hw).1 a

theorem wide_ne (t : Fin 257) : Twist.base t (Twist.wide t) ≠ 0 := fun z =>
  Twist.price.1 t (measure_mono_null_ae (kept_wide t) z)

theorem long_prob (t : Fin 257) : IsProbabilityMeasure (long t) := by
  rw [long_eq]
  refine cond_isProbabilityMeasure ?_
  rw [map_reals.measure_preimage (measurableSet_wide t).nullMeasurableSet, even_wide]
  exact wide_ne t

theorem long_reals (t : Fin 257) : MeasurePreserving reals (long t) even[|Twist.wide t] :=
  ⟨measurable_reals, by rw [long_eq, Twist.map_cond _ measurable_reals (measurableSet_wide t), map_reals.map_eq]⟩

theorem ae_long (t : Fin 257) : ∀ᵐ g ∂long t, Twist.InUnit (reals g) ∧ placed t g ≠ 0 := by
  filter_upwards [(long_reals t).quasiMeasurePreserving.ae
    (Filter.Eventually.and (cond_absolutelyContinuous.ae_le ae_even) (ae_cond_mem (measurableSet_wide t)))] with g h
  exact ⟨h.1, ideal_reals t g ▸ norm_pos_iff.1 ((Twist.edge_pos t).trans_le h.2)⟩

theorem measurable_placed (t : Fin 257) : Measurable (placed t) := by
  rw [← funext (ideal_reals t)]; exact (Twist.idealLaw t).1.comp measurable_reals

variable {t : Fin 257} {Q : Vec 257 ≃ₗᵢ[ℝ] Vec 257}

theorem apply_below (h : Twist.Fixes t Q) (x : Vec 257) {i : Fin 257} (hi : i < t) : Q x i = x i := by
  have := Q.inner_map_map (Twist.axis i) x
  rw [h i hi] at this
  simpa [EuclideanSpace.inner_single_left] using this

theorem placed_fill {x : Vec 257} (h : ∀ i < t, x i = 0) (g : Normals) : placed t (fill t x g) = x := by
  ext i
  simp only [placed, fill]
  by_cases c : t ≤ i
  · have : t.val ≤ i.val := c
    rw [if_pos c, dif_pos (by omega)]
    exact congrArg x (Fin.ext (by simp only []; omega))
  · rw [if_neg c, h i (not_le.1 c)]

theorem placed_turn (h : Twist.Fixes t Q) (g : Normals) : placed t (fill t (Q (placed t g)) g) = Q (placed t g) :=
  placed_fill (fun _ hi => (apply_below h _ hi).trans (if_neg (not_le.2 hi))) g

theorem fill_placed (g : Normals) : fill t (placed t g) g = g := funext fun k => by
  simp only [placed, fill]
  split_ifs with a b
  · exact congrArg g (Fin.ext (by simp only []; omega))
  · exact absurd (Nat.le_add_right _ _) b
  · rfl

theorem sum_fill (x : Vec 257) (g : Normals) : ∑ k, fill t x g k ^ 2 =
    ‖Twist.take t x‖ ^ 2 + ∑ k : Fin (t + 1), g ⟨Twist.len t + k, by have := Twist.add_len t; omega⟩ ^ 2 := by
  have l := Twist.add_len t
  rw [Twist.sum_split (a := Twist.len t) (b := t + 1) (by omega), EuclideanSpace.real_norm_sq_eq]
  congr 1 <;> refine sum_congr rfl fun k _ => ?_
  · rw [fill, dif_pos (by simp only []; omega)]; rfl
  · rw [fill, dif_neg (by simp only []; omega)]

/-- The map of all values that turns those which vector `t` reads. -/
def spin (h : Twist.Fixes t Q) : Vec 258 →ₗᵢ[ℝ] Vec 258 where
  toFun y := WithLp.toLp 2 (fill t (Q (placed t y.ofLp)) y.ofLp)
  map_add' x y := by
    have : placed t (x + y).ofLp = placed t x.ofLp + placed t y.ofLp := by
      ext i; simp only [placed, PiLp.add_apply]; split_ifs <;> simp
    ext k
    simp only [this, map_add, fill, PiLp.add_apply]
    split_ifs <;> rfl
  map_smul' c x := by
    have : placed t (c • x).ofLp = c • placed t x.ofLp := by
      ext i; simp only [placed, PiLp.smul_apply]; split_ifs <;> simp
    ext k
    simp only [this, map_smul, fill, PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine (sum_fill _ _).trans (Eq.trans ?_ ((sum_fill (t := t) (placed t y.ofLp) y.ofLp).symm.trans (by rw [fill_placed])))
    rw [Twist.norm_take, Twist.norm_take, Q.norm_map]
    congr 2
    exact sum_congr rfl fun i _ => by rw [apply_below h _ i.2]

theorem turn_normal (h : Twist.Fixes t Q) : MeasurePreserving (fun g => fill t (Q (placed t g)) g) normal normal := by
  let e : Vec 258 ≃ᵐ Normals := (MeasurableEquiv.toLp 2 _).symm
  have a : MeasurePreserving e.symm normal (stdGaussian (Vec 258)) := ⟨e.symm.measurable, map_pi_eq_stdGaussian⟩
  let R := (spin h).toLinearIsometryEquiv rfl
  exact (a.symm _).comp ((⟨R.continuous.measurable, stdGaussian_map R⟩ : MeasurePreserving R _ _).comp a)

theorem turn_long (h : Twist.Fixes t Q) : MeasurePreserving (fun g => fill t (Q (placed t g)) g) (long t) (long t) := by
  have m := turn_normal h
  refine ⟨m.measurable, ?_⟩
  have := Twist.map_cond normal m.measurable (measurable_reals (measurableSet_wide t))
  rw [m.map_eq, ← long_eq] at this
  refine Eq.trans (congrArg (Measure.map _) ((long_eq t).trans (congrArg (normal[|·]) (Set.ext fun g => ?_)))) this
  simp only [Set.mem_preimage, Twist.wide, Set.mem_ofPred_eq, ideal_reals, placed_turn h, Q.norm_map]

theorem step_long (t : Fin 257) : Twist.Step t (long t) (factorOf t) := by
  have s := Twist.step_factor Twist.wordLaw Twist.idealLaw t
  refine ⟨s.meas.comp (f := fun p : Normals × Vec 257 => (reals p.1, p.2))
    ((measurable_reals.comp measurable_fst).prodMk measurable_snd), fun g => s.fix _, fun Q h => ?_⟩
  have m : Measurable fun g => ‖placed t g‖⁻¹ • placed t g := (measurable_placed t).norm.inv.smul (measurable_placed t)
  have e : (fun g => factorOf t g (Twist.axis t)) =ᵐ[long t] fun g => ‖placed t g‖⁻¹ • placed t g :=
    (ae_long t).mono fun g hg => by
      have := Twist.factor_axis t (reals g) (ideal_reals t g ▸ hg.2)
      rwa [ideal_reals] at this
  rw [Measure.map_congr e, Measure.map_map Q.continuous.measurable m]
  conv_rhs => rw [← (turn_long h).map_eq, Measure.map_map m (turn_long h).measurable]
  congr 1
  funext g
  simp only [Function.comp_apply, placed_turn h, Q.norm_map, map_smul]
end Pairs

theorem behind' : Behind := ⟨Pairs.measurable_reals, Pairs.ideal_reals, Pairs.long_prob, Pairs.ae_long,
  fun _ _ h => Pairs.turn_long h, Pairs.step_long⟩

end Glaze.Game.Heavy
