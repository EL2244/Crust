import Glaze.Proof.Sphere
import Glaze.Proof.Top

/-! # Glaze, lemma 3: the coin forces the direction and the index -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

theorem forcedDirection : ForcedDirection := by
  intro n T _ τ _ rot hHaar hrot u hu
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have : u = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at hu; exact zero_ne_one hu
  have := sphereLaw_prob hn
  -- every unit vector is carried to the same law
  have hsame : ∀ w : Vec n, ‖w‖ = 1 → τ.map (fun t => rot t w) = τ.map (fun t => rot t u) := by
    intro w hw
    obtain ⟨f, hf, hfr⟩ := hHaar (Submodule.reflection (ℝ ∙ (u - w))ᗮ)
    have hmu : Measurable fun t => rot t u := by exact hrot.comp (measurable_id.prodMk measurable_const)
    have e : (fun t => rot t w) = (fun t => rot t u) ∘ f := by
      funext t
      simp only [Function.comp_apply, hfr, LinearIsometryEquiv.trans_apply,
        Submodule.reflection_sub (hu.trans hw.symm)]
    rw [e, ← Measure.map_map hmu hf.measurable, hf.map_eq]
  ext A hA
  have hm : Measurable fun p : T × Vec n => rot p.1 p.2 := hrot
  -- the joint law computed two ways
  have h1 : (τ.prod (sphereLaw n)).map (fun p => rot p.1 p.2) A = sphereLaw n A := by
    rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA)]
    have : ∀ t, sphereLaw n (Prod.mk t ⁻¹' ((fun p : T × Vec n => rot p.1 p.2) ⁻¹' A)) = sphereLaw n A := by
      intro t
      show sphereLaw n ((rot t) ⁻¹' A) = _
      rw [← Measure.map_apply (rot t).continuous.measurable hA, sphereInvariant]
    simp_rw [this, lintegral_const, measure_univ, mul_one]
  have h2 : (τ.prod (sphereLaw n)).map (fun p => rot p.1 p.2) A = τ.map (fun t => rot t u) A := by
    rw [Measure.map_apply hm hA, Measure.prod_apply_symm (hm hA)]
    have : ∀ᵐ w ∂sphereLaw n, τ ((fun t => (t, w)) ⁻¹' ((fun p : T × Vec n => rot p.1 p.2) ⁻¹' A)) =
        τ.map (fun t => rot t u) A := by
      filter_upwards [sphereLaw_ae_norm n] with w hw
      rw [← hsame w hw, Measure.map_apply (by exact hrot.comp (measurable_id.prodMk measurable_const) :
        Measurable fun t => rot t w) hA]
      rfl
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  rw [← h2, h1]

/-- The uniform law on a finite group is unchanged by a shift. -/
lemma unif_map_add {I : Type} [Fintype I] [AddCommGroup I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (e : I) : (unif I).map (e + ·) = unif I := by
  have hm : Measurable (e + · : I → I) := measurable_of_finite _
  refine Measure.ext_iff_singleton.mpr fun a => ?_
  rw [Measure.map_apply hm (measurableSet_singleton a), Set.preimage_add_left_singleton, unif, Measure.smul_apply,
    Measure.smul_apply, Measure.count_singleton, Measure.count_singleton]

/-- The law of `-⟨k, v⟩` for a uniform `v` and `‖k‖ = B` is `projLaw`. -/
lemma sphereLaw_map_inner (n : ℕ) (key : Vec (n + 1)) (B : ℝ) (hk : ‖key‖ = B) (hB : 0 ≤ B) :
    (sphereLaw (n + 1)).map (fun v => -⟪key, v⟫) = projLaw n B := by
  rw [projLaw]
  rcases eq_or_lt_of_le hB with h0 | hpos
  · subst h0
    have : key = 0 := norm_eq_zero.mp hk
    subst this
    congr 1; funext v; simp
  set e0 : Vec (n + 1) := EuclideanSpace.single 0 1
  set kh : Vec (n + 1) := (-B⁻¹) • key
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hkh : ‖kh‖ = 1 := by
    simp [kh, norm_smul, hk, abs_of_pos hpos, hpos.ne']
  set L := Submodule.reflection (ℝ ∙ (kh - e0))ᗮ
  have hL : L kh = e0 := Submodule.reflection_sub (hkh.trans he0.symm)
  have hfun : (fun v : Vec (n + 1) => -⟪key, v⟫) = (fun u : Vec (n + 1) => B * u 0) ∘ L := by
    funext v
    simp only [Function.comp_apply]
    have h1 : (L v) 0 = ⟪e0, L v⟫ := by simp [e0, EuclideanSpace.inner_single_left]
    have h2 : ⟪e0, L v⟫ = ⟪kh, v⟫ := by
      rw [← hL, LinearIsometryEquiv.inner_map_map]
    rw [h1, h2]
    simp only [kh, inner_smul_left, RCLike.conj_to_real]
    field_simp
  rw [hfun, ← Measure.map_map (by fun_prop) L.continuous.measurable, sphereInvariant]

theorem forcedScore : ForcedScore := by
  intro n T _ τ _ rot I _ _ _ _ _ dir key B e hHaar hrot hdir hkey hB
  have hmap : Measurable fun t => rot t dir := by exact hrot.comp (measurable_id.prodMk measurable_const)
  have e1 : (fun p : T × I => (-⟪key, rot p.1 dir⟫, e + p.2)) =
      Prod.map (fun t => -⟪key, rot t dir⟫) (e + ·) := rfl
  rw [e1, ← Measure.map_prod_map _ _ (by fun_prop) (measurable_of_finite _), unif_map_add,
    show (fun t => -⟪key, rot t dir⟫) = (fun v => -⟪key, v⟫) ∘ fun t => rot t dir from rfl,
    ← Measure.map_map (by fun_prop) hmap, forcedDirection (n + 1) T τ rot hHaar hrot dir hdir,
    sphereLaw_map_inner n key B hkey hB]

end Glaze
