import Ml87.Glaze.Centred.Game.Proof.Heavy.Reals
import Ml87.Glaze.Centred.Game.Proof.Heavy.Averaging
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Orbit` at the constants of ML-DSA-87.
/-! # Invariant measures on one orbit -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Twist (axis Fixes)

/-! ## A direction from its cosine -/
namespace Orbit
theorem measurable_toward : Measurable fun p : Vec 257 × ℝ × Vec 257 => toward p.1 p.2.1 p.2.2 := by
  unfold toward direction; fun_prop

theorem direction_map (Q : Isom 257) (v : Vec 257) : direction (Q v) = Q (direction v) := by
  rw [direction, direction, Q.norm_map, map_smul]

theorem toward_map (Q : Isom 257) (z : Vec 257) (u : ℝ) (g : Vec 257) : toward (Q z) u (Q g) = Q (toward z u g) := by
  have : Q g - ⟪direction z, g⟫ • Q (direction z) = Q (g - ⟪direction z, g⟫ • direction z) := by rw [map_sub, map_smul]
  rw [toward, toward, direction_map, Q.inner_map_map, this, direction_map, map_add, map_smul, map_smul]

theorem norm_direction {v : Vec 257} (h : v ≠ 0) : ‖direction v‖ = 1 := norm_smul_inv_norm h

theorem smul_direction (v : Vec 257) : ‖v‖ • direction v = v := by
  by_cases h : v = 0
  · simp [h]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem inner_eq_direction (x z : Vec 257) : ⟪x, z⟫ = ‖z‖ * ⟪direction z, x⟫ := by
  rw [← real_inner_smul_left, smul_direction, real_inner_comm]

/-- `g` is off the line of `z`. -/
def Off (z g : Vec 257) : Prop := g - ⟪direction z, g⟫ • direction z ≠ 0

theorem inner_across {z : Vec 257} (h : z ≠ 0) (g : Vec 257) : ⟪direction z, direction (g - ⟪direction z, g⟫ • direction z)⟫ = 0 := by
  rw [direction.eq_1 (g - _), real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_direction h]
  simp

theorem inner_toward {z : Vec 257} (h : z ≠ 0) (u : ℝ) (g : Vec 257) : ⟪direction z, toward z u g⟫ = u := by
  rw [toward, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_across h, real_inner_self_eq_norm_sq, norm_direction h]
  simp

theorem norm_toward {z g : Vec 257} {u : ℝ} (h : z ≠ 0) (hu : u ^ 2 ≤ 1) (ho : u ^ 2 = 1 ∨ Off z g) : ‖toward z u g‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, toward, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_across h,
    norm_smul, norm_smul, norm_direction h, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, sq_sqrt (sub_nonneg.2 hu)]
  rcases ho with e | e
  · rw [e]; simp
  · rw [norm_direction e]; ring

theorem toward_zero (g : Vec 257) : toward 0 0 g = direction g := by simp [toward, direction]

theorem Off.of_ne {z g : Vec 257} {Q : Isom 257} {i j : Fin 257} (hQ : Q (direction z) = axis i) (ij : j ≠ i) (h : Q g j ≠ 0) : Off z g :=
  fun e => h (by rw [sub_eq_zero.1 e, map_smul, hQ]; simp [ij])

theorem ae_off {k : Vec 257} (hk : k ≠ 0) : ∀ᵐ g ∂stdGaussian (Vec 257), Off k g := by
  obtain ⟨Q, -, hQ⟩ := exists_pins (S := ∅) (x := direction k) (x' := axis 0) (by simp [norm_direction hk]) (by simp)
  have a : ∀ᵐ g ∂stdGaussian (Vec 257), g 1 ≠ 0 := by
    have ms : MeasurableSet {g : Vec 257 | g 1 ≠ 0} := (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    rw [← map_pi_eq_stdGaussian, ae_map_iff (by fun_prop) ms]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact Measure.ae_eval_ne (fun _ : Fin 257 => gaussianReal 0 1) 1 0
  have m : MeasurePreserving Q (stdGaussian (Vec 257)) (stdGaussian (Vec 257)) := ⟨Q.continuous.measurable, stdGaussian_map Q⟩
  exact (m.quasiMeasurePreserving.ae a).mono fun g h => .of_ne hQ (by decide) h
end Orbit
open Orbit

theorem towards : Toward := by
  refine ⟨measurable_toward, fun k hk => ?_⟩
  have := sphereLaw_prob (n := 257) (by norm_num)
  have := projLaw_prob 256 1
  have mi : Measurable fun y : Vec 257 => ⟪direction k, y⟫ := by fun_prop
  have mt : Measurable fun p : ℝ × Vec 257 => (p.1, toward k p.1 p.2) :=
    measurable_fst.prodMk (measurable_toward.comp (f := fun p : ℝ × Vec 257 => (k, p)) measurable_prodMk_left)
  have ms : Measurable fun y : Vec 257 => (⟪direction k, y⟫, y) := mi.prodMk measurable_id
  have pi : MeasurePreserving (fun y : Vec 257 => ⟪direction k, y⟫) (sphereLaw 257) (projLaw 256 1) := ⟨mi, by
    simpa using sphereLaw_map_inner 256 (-direction k) 1 (by rw [norm_neg, norm_direction hk]) zero_le_one⟩
  have mq (Q : Isom 257) : Measurable (Prod.map id Q : ℝ × Vec 257 → ℝ × Vec 257) := measurable_id.prodMap Q.continuous.measurable
  refine eq_of_orbit {k} (fun Q => Prod.map id Q) ?_ (fun _ _ _ _ _ => rfl) (fun Q hQ => ?_) (fun Q hQ => ?_)
    (MeasurePreserving.comp ⟨mt, rfl⟩ (pi.prod (.id (stdGaussian (Vec 257)))))
    (MeasurePreserving.comp ⟨ms, rfl⟩ measurePreserving_fst) ?_
  · exact measurable_snd.fst.prodMk ((Witness.haar_exists 257).2.2.comp
      (f := fun p : Witness.Rot 257 × ℝ × Vec 257 => (p.1, p.2.2)) (by fun_prop))
  · have m := (MeasurePreserving.id (projLaw 256 1)).prod (⟨Q.continuous.measurable, stdGaussian_map Q⟩ : MeasurePreserving Q _ _)
    conv_rhs => rw [← m.map_eq]
    rw [Measure.map_map (mq Q) mt, Measure.map_map mt (mq Q)]
    congr 1; funext p
    simp only [Function.comp, Prod.map, id, ← toward_map, hQ k rfl]
  · conv_rhs => rw [← sphereInvariant 257 Q]
    rw [Measure.map_map (mq Q) ms, Measure.map_map ms Q.continuous.measurable]
    congr 1; funext y
    simp only [Function.comp, Prod.map, id]
    rw [← Q.inner_map_map, ← direction_map, hQ k rfl]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (sphereLaw_ae_norm 257), Measure.quasiMeasurePreserving_snd.ae (ae_off hk)]
      with p h1 h2
    have c : ⟪direction k, p.1⟫ ^ 2 ≤ 1 := by
      have := abs_real_inner_le_norm (direction k) p.1
      rw [norm_direction hk, h1, one_mul] at this
      exact (sq_le_one_iff_abs_le_one _).2 this
    obtain ⟨Q, hQ, e⟩ := exists_pins (S := {k}) (x := p.1) (x' := toward k ⟪direction k, p.1⟫ p.2)
      (h1.trans (norm_toward hk c (.inr h2)).symm) fun s hs => by
        rw [show s = k from hs, inner_eq_direction p.1 k, inner_eq_direction _ k, inner_toward hk]
    exact ⟨Q, hQ, Prod.ext rfl e⟩

/-! ## One vector -/
namespace Orbit
variable {t : Fin 257} {Q R : Isom 257}
/-- The vector is zero below the place `t`. -/
def Late (t : Fin 257) (x : Vec 257) : Prop := ∀ i < t, x i = 0
/-- The values that vector `t` reads, moved by `Q`. -/
def spin (t : Fin 257) (Q : Isom 257) (g : Normals) : Normals := fill t (Q (placed t g)) g

theorem inner_axis (x : Vec 257) (i : Fin 257) : ⟪x, axis i⟫ = x i := by rw [EuclideanSpace.inner_single_right]; simp
theorem apply_of_fixes (h : Fixes t Q) (z : Vec 257) {i : Fin 257} (hi : i < t) : Q z i = z i := by
  rw [← inner_axis, ← h i hi, Q.inner_map_map, inner_axis]
theorem Late.map {x : Vec 257} (hx : Late t x) (h : Fixes t Q) : Late t (Q x) := fun i hi => by rw [apply_of_fixes h x hi, hx i hi]
theorem Late.smul {x : Vec 257} (hx : Late t x) (c : ℝ) : Late t (c • x) := fun i hi => by simp [hx i hi]
theorem Late.toward {z g : Vec 257} (hz : Late t z) (hg : Late t g) (u : ℝ) : Late t (toward z u g) := fun i hi => by
  simp [Heavy.toward, direction, hz i hi, hg i hi]
theorem late_placed (g : Normals) : Late t (placed t g) := fun _ hi => dif_neg (not_le.2 hi)
theorem late_tailOf (z : Vec 257) : Late t (tailOf t z) := fun _ hi => if_neg (not_le.2 hi)
theorem Late.tailOf {x : Vec 257} (hx : Late t x) : tailOf t x = x := by
  ext i; by_cases h : t ≤ i
  · exact if_pos h
  · exact (if_neg h).trans (hx i (not_le.1 h)).symm
theorem Late.inner_tailOf {x : Vec 257} (hx : Late t x) (z : Vec 257) : ⟪x, Heavy.tailOf t z⟫ = ⟪x, z⟫ := by
  simp only [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : t ≤ i
  · rw [show Heavy.tailOf t z i = z i from if_pos h]
  · simp [hx i (not_le.1 h)]
theorem Late.last {x : Vec 257} (hx : Late (Fin.last 256) x) : ∃ c : ℝ, x = c • axis (Fin.last 256) := by
  refine ⟨x (Fin.last 256), ?_⟩
  ext i; rcases (Fin.le_last i).eq_or_lt with rfl | h
  · simp
  · rw [hx i h, PiLp.smul_apply, PiLp.single_apply, if_neg h.ne, smul_zero]
theorem Late.abs_inner {x y : Vec 257} (hx : Late (Fin.last 256) x) (hy : Late (Fin.last 256) y) : |⟪x, y⟫| = ‖x‖ * ‖y‖ := by
  obtain ⟨c, rfl⟩ := hx.last
  obtain ⟨d, rfl⟩ := hy.last
  rw [real_inner_smul_left, real_inner_smul_right, inner_axis]
  simp [norm_smul, abs_mul]

theorem tailOf_eq (z : Vec 257) : tailOf t z = z - ∑ i with i < t, z i • axis i := by
  ext j; by_cases h : t ≤ j
  · simp [tailOf, h, Pi.single_apply, not_lt.2 h]
  · simp [tailOf, h, Pi.single_apply, not_le.1 h]
theorem tailOf_map (h : Fixes t Q) (z : Vec 257) : tailOf t (Q z) = Q (tailOf t z) := by
  rw [tailOf_eq, tailOf_eq, map_sub, map_sum]
  congr 1
  exact sum_congr rfl fun i hi => by rw [map_smul, h i (mem_filter.1 hi).2, apply_of_fixes h z (mem_filter.1 hi).2]

theorem placed_fill (x : Vec 257) (g : Normals) : placed t (fill t x g) = tailOf t x := by
  ext i; by_cases h : t ≤ i
  · have e : t.val + (i - t) = i := Nat.add_sub_cancel' h
    simp [placed, tailOf, fill, h, e]
  · simp [placed, tailOf, h]
theorem fill_fill (x x' : Vec 257) (g : Normals) : fill t x (fill t x' g) = fill t x g := by
  funext k; simp only [fill]; split_ifs <;> rfl
theorem placed_spin (h : Fixes t Q) (g : Normals) : placed t (spin t Q g) = Q (placed t g) := by
  rw [spin, placed_fill, ((late_placed g).map h).tailOf]
theorem spin_trans (h : Fixes t Q) (g : Normals) : spin t (Q.trans R) g = spin t R (spin t Q g) := by
  rw [spin.eq_1 t R, placed_spin h, spin, spin, fill_fill]; rfl
theorem aimed_spin (h : Fixes t Q) (a z : Vec 257) (g : Normals) : aimed a (Q z) t (spin t Q g) = spin t Q (aimed a z t g) := by
  rw [aimed_eq, aimed_eq]
  split_ifs
  · rfl
  rw [placed_spin h, tailOf_map h, Q.norm_map, toward_map, spin, spin, fill_fill, fill_fill, placed_fill,
    (((late_tailOf z).toward (late_placed g) _).smul _).tailOf, map_smul]

theorem measurable_placed : Measurable (placed t) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  split_ifs <;> fun_prop
theorem measurable_tailOf : Measurable (tailOf t) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  split_ifs <;> fun_prop
theorem measurable_fill : Measurable fun p : Vec 257 × Normals => fill t p.1 p.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold fill; split_ifs <;> fun_prop
theorem measurable_aimed (a : Vec 257) : Measurable fun p : Vec 257 × Normals => aimed a p.1 t p.2 := by
  have mp : Measurable fun p : Vec 257 × Normals => placed t p.2 := measurable_placed.comp measurable_snd
  have mt : Measurable fun p : Vec 257 × Normals => tailOf t p.1 := measurable_tailOf.comp measurable_fst
  simp only [aimed_eq]
  split_ifs
  · exact measurable_snd
  exact measurable_fill.comp (f := fun p : Vec 257 × Normals => (‖placed t p.2‖ • toward (tailOf t p.1) (a t / ‖tailOf t a‖) (placed t p.2), p.2))
    ((mp.norm.smul (measurable_toward.comp (f := fun p : Vec 257 × Normals => (tailOf t p.1, a t / ‖tailOf t a‖, placed t p.2))
      (mt.prodMk (measurable_const.prodMk mp)))).prodMk measurable_snd)

/-- The axes below the place `t`. -/
def lowAxes (t : Fin 257) : Set (Vec 257) := {s | ∃ i < t, s = axis i}
theorem pins_iff : Pins (lowAxes t) Q ↔ Fixes t Q := ⟨fun h i hi => h _ ⟨i, hi, rfl⟩, fun h _ ⟨i, hi, e⟩ => e ▸ h i hi⟩

theorem factorOf_axis {g : Normals} (h : placed t g ≠ 0) : factorOf t g (axis t) = direction (placed t g) := by
  rw [factorOf, Twist.factor_axis _ _ (by rwa [behind'.ideal]), behind'.ideal, direction]

theorem ae_off_long (ht : t ≠ Fin.last 256) {z : Vec 257} (hz : Late t z) (h0 : z ≠ 0) : ∀ᵐ g ∂long t, Off z (placed t g) := by
  obtain ⟨Q, hQ, e⟩ := exists_pins (S := lowAxes t) (x := direction z) (x' := axis t) (by simp [norm_direction h0]) fun s ⟨i, hi, e⟩ => by
    rw [e, inner_axis, inner_axis, direction, hz.smul _ i hi]; simp [hi.ne]
  have a : ∀ᵐ g ∂long t, g 1 ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact cond_absolutelyContinuous.ae_le (Measure.ae_eval_ne (fun _ : Fin 258 => gaussianReal 0 1) 1 0)
  have l : t.val + (1 : Fin 258).val < 257 := by have := Fin.val_lt_last ht; simp; omega
  refine ((behind'.turn t Q (pins_iff.1 hQ)).quasiMeasurePreserving.ae a).mono fun g h => .of_ne e (j := ⟨_, l⟩) ?_ ?_
  · exact Fin.ne_of_val_ne (by simp)
  · rwa [fill, dif_pos l] at h

/-- The turned vector and `z` lie in the orbit of the vector and `w`. -/
theorem exists_aim {a p w z : Vec 257} (hp : Late t p) (p0 : p ≠ 0) (hn : ‖w‖ = ‖z‖) (hi : ∀ i < t, w i = z i) (hc : ⟪direction p, w⟫ = a t)
    (ho : t ≠ Fin.last 256 → tailOf t z ≠ 0 → Off (tailOf t z) p) :
    ∃ Q, Fixes t Q ∧ Q p = ‖p‖ • toward (tailOf t z) (a t / ‖tailOf t z‖) p ∧ Q w = z := by
  have iw : ∀ s ∈ lowAxes t, ⟪w, s⟫ = ⟪z, s⟫ := fun s ⟨i, h, e⟩ => by rw [e, inner_axis, inner_axis, hi i h]
  obtain ⟨R, hR, e⟩ := exists_pins hn iw
  have nt : ‖tailOf t z‖ = ‖tailOf t w‖ := by rw [← e, tailOf_map (pins_iff.1 hR), R.norm_map]
  have ld : Late t (direction p) := hp.smul _
  have hc' : ⟪direction p, tailOf t w⟫ = a t := by rw [ld.inner_tailOf, hc]
  have le : |a t| ≤ ‖tailOf t z‖ := by
    have := abs_real_inner_le_norm (direction p) (tailOf t w)
    rwa [hc', norm_direction p0, one_mul, ← nt] at this
  have lt := ((late_tailOf z).toward hp (a t / ‖tailOf t z‖)).smul ‖p‖
  have key : ‖toward (tailOf t z) (a t / ‖tailOf t z‖) p‖ = 1 ∧ ⟪toward (tailOf t z) (a t / ‖tailOf t z‖) p, tailOf t z⟫ = a t := by
    by_cases h0 : tailOf t z = 0
    · rw [h0, norm_zero] at le
      rw [h0, norm_zero, div_zero, toward_zero, inner_zero_right]
      exact ⟨norm_direction p0, (abs_nonpos_iff.1 le).symm⟩
    have n0 := norm_pos_iff.2 h0
    refine ⟨norm_toward h0 ?_ ?_, by rw [inner_eq_direction, inner_toward h0, mul_div_cancel₀ _ n0.ne']⟩
    · rw [sq_le_one_iff_abs_le_one, abs_div, abs_norm]; exact (div_le_one n0).2 le
    · refine (eq_or_ne t (Fin.last 256)).imp (fun h => ?_) fun h => ho h h0
      subst h
      have := ld.abs_inner (late_tailOf w)
      rw [hc', norm_direction p0, one_mul, ← nt] at this
      rw [← sq_abs, abs_div, abs_norm, this, div_self n0.ne', one_pow]
  obtain ⟨Q, hQ, e⟩ := exists_pins₂ (S := lowAxes t) (x := p) (x' := ‖p‖ • toward (tailOf t z) (a t / ‖tailOf t z‖) p) (y := w) (y' := z)
    (by rw [norm_smul, key.1, norm_norm, mul_one]) hn
    (by rw [inner_eq_direction, hc, real_inner_comm, ← lt.inner_tailOf, real_inner_smul_left, key.2])
    (fun s ⟨i, h, e⟩ => by rw [e, inner_axis, inner_axis, hp i h, lt i h]) iw
  exact ⟨Q, pins_iff.1 hQ, e⟩
theorem aimed_of_norm {a z : Vec 257} {g : Normals} (hn : ‖z‖ = ‖a‖) (hi : ∀ i < t, z i = a i) (p0 : placed t g ≠ 0) :
    aimed a z t g = fill t (‖placed t g‖ • toward (tailOf t z) (a t / ‖tailOf t z‖) (placed t g)) g := by
  obtain ⟨R, hR, e⟩ := exists_pins (S := lowAxes t) hn fun s ⟨i, h, e⟩ => by rw [e, inner_axis, inner_axis, hi i h]
  have nt : ‖tailOf t a‖ = ‖tailOf t z‖ := by rw [← e, tailOf_map (pins_iff.1 hR), R.norm_map]
  rw [aimed_eq, nt]
  split_ifs with c
  · rw [c, norm_zero, eq_comm, norm_eq_zero] at nt
    rw [nt, norm_zero, div_zero, toward_zero, direction, smul_inv_smul₀ (norm_ne_zero_iff.2 p0), Pairs.fill_placed]
  · rfl
end Orbit

theorem oneStep : OneStep := by
  intro t a ν _ hν ha
  have := behind'.prob t
  have st := behind'.step t
  set ν' := ((long t).prod ν).map fun p => factorOf t p.1 p.2
  have : IsProbabilityMeasure ν' := (Measure.isProbabilityMeasure_map_iff st.meas.aemeasurable).2 inferInstance
  have mA : Measurable fun p : Vec 257 × Normals => (aimed a p.1 t p.2, p.1) := (measurable_aimed a).prodMk measurable_fst
  have mF : Measurable fun p : Normals × Vec 257 => (p.1, factorOf t p.1 p.2) := measurable_fst.prodMk st.meas
  have mq {Q : Isom 257} (h : Fixes t Q) : Measurable (Prod.map (spin t Q) Q) := (behind'.turn t Q h).measurable.prodMap Q.continuous.measurable
  refine eq_of_orbit (lowAxes t) (fun Q => Prod.map (spin t Q) Q) ?_ (fun _ _ _ h _ => Prod.ext (spin_trans (pins_iff.1 h) _) rfl)
    (fun Q hQ => ?_) (fun Q hQ => ?_) (Λ := (ν'.prod (long t)).prod ν) (MeasurePreserving.comp ⟨mA, rfl⟩ measurePreserving_fst)
    (MeasurePreserving.comp ⟨mF, rfl⟩ (measurePreserving_snd.prod (.id ν))) ?_
  · have hm := (Witness.haar_exists 257).2.2
    exact (measurable_fill.comp (f := fun p : Witness.Rot 257 × Normals × Vec 257 => (Unitary.linearIsometryEquiv p.1 (placed t p.2.1), p.2.1))
      ((hm.comp (f := fun p : Witness.Rot 257 × Normals × Vec 257 => (p.1, placed t p.2.1))
        (measurable_fst.prodMk (measurable_placed.comp measurable_snd.fst))).prodMk measurable_snd.fst)).prodMk
      (hm.comp (f := fun p : Witness.Rot 257 × Normals × Vec 257 => (p.1, p.2.2)) (by fun_prop))
  · rw [pins_iff] at hQ
    have m := (⟨Q.continuous.measurable, st.invariant hν Q hQ⟩ : MeasurePreserving Q ν' ν').prod (behind'.turn t Q hQ)
    conv_rhs => rw [← m.map_eq]
    rw [Measure.map_map (mq hQ) mA, Measure.map_map mA m.measurable]
    congr 1; funext p
    exact Prod.ext (aimed_spin hQ a p.1 p.2).symm rfl
  · rw [pins_iff] at hQ
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have md : Measurable fun g => direction (placed t g) := by have := @measurable_placed t; unfold direction; fun_prop
    have mΨ : Measurable fun g => ∫⁻ y, f (g, Twist.house (axis t - direction (placed t g)) y) ∂ν :=
      (hf.comp (measurable_fst.prodMk (Twist.measurable_house.comp
        (f := fun p : Normals × Vec 257 => (axis t - direction (placed t p.1), p.2))
        ((measurable_const.sub (md.comp measurable_fst)).prodMk measurable_snd)))).lintegral_prod_right'
    rw [Measure.map_map (mq hQ) mF, lintegral_map hf ((mq hQ).comp mF), lintegral_map hf mF,
      lintegral_prod _ (by exact (hf.comp ((mq hQ).comp mF)).aemeasurable), lintegral_prod _ (by exact (hf.comp mF).aemeasurable)]
    calc _ = ∫⁻ g, ∫⁻ y, f (spin t Q g, Twist.house (axis t - direction (placed t (spin t Q g))) y) ∂ν ∂long t :=
          lintegral_congr_ae ((behind'.ae t).mono fun g hg => by
            have := Twist.lintegral_fixes hν ((st.fix g).trans hQ) (f := fun y => f (spin t Q g, y)) (hf.comp measurable_prodMk_left)
            rw [LinearIsometryEquiv.trans_apply _ _ (axis t), factorOf_axis hg.2, ← direction_map, ← placed_spin hQ] at this
            exact this)
      _ = _ := by
          refine ((behind'.turn t Q hQ).lintegral_comp mΨ).trans (lintegral_congr_ae ((behind'.ae t).mono fun g hg => ?_))
          have := Twist.lintegral_fixes hν (st.fix g) (f := fun y => f (g, y)) (hf.comp measurable_prodMk_left)
          rw [factorOf_axis hg.2] at this
          exact this.symm
  · have hz : ∀ᵐ z ∂ν', ‖z‖ = ‖a‖ ∧ ∀ i < t, z i = a i := by
      rw [ae_map_iff st.meas.aemeasurable (by measurability)]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with p hp
      exact ⟨by rw [LinearIsometryEquiv.norm_map, hp.1], fun i hi => by rw [apply_of_fixes (st.fix _) _ hi, hp.2 i hi.le]⟩
    have ho : ∀ᵐ p ∂ν'.prod (long t), t ≠ Fin.last 256 → tailOf t p.1 ≠ 0 → Off (tailOf t p.1) (placed t p.2) := by
      have := @measurable_placed t
      have := @measurable_tailOf t
      rw [Measure.ae_prod_iff_ae_ae (by unfold Off direction; measurability)]
      refine .of_forall fun z => ?_
      by_cases ht : t = Fin.last 256
      · simp [ht]
      by_cases h0 : tailOf t z = 0
      · simp [h0]
      exact (ae_off_long ht (late_tailOf z) h0).mono fun g h _ _ => h
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho, Measure.quasiMeasurePreserving_snd.ae ha,
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hz),
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (behind'.ae t))] with ⟨⟨z, g⟩, y⟩ h1 h2 h3 h4
    obtain ⟨Q, hQ, e, e'⟩ := exists_aim (a := a) (w := factorOf t g y) (z := z) (late_placed g) h4.2
      (by rw [LinearIsometryEquiv.norm_map, h2.1, h3.1]) (fun i hi => by rw [apply_of_fixes (st.fix g) _ hi, h2.2 i hi.le, h3.2 i hi])
      (by rw [← factorOf_axis h4.2, LinearIsometryEquiv.inner_map_map, real_inner_comm, inner_axis, h2.2 t le_rfl]) h1
    exact ⟨Q, pins_iff.2 hQ, Prod.ext ((congrArg (fill t · g) e).trans (aimed_of_norm h3.1 h3.2 h4.2).symm) e'⟩

end Glaze.Game.Heavy
