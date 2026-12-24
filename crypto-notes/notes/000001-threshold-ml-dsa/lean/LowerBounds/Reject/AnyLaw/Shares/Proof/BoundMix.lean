import LowerBounds.Reject.AnyLaw.Shares.Statement
import LowerBounds.Reject.Masked.Proof.Gap
import LowerBounds.Reject.Masked.Proof.Tens
/-! # Drawing a part of the key material again -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Mix
open MeasureTheory ProbabilityTheory Finset Real
open LowerBounds.Reject.Masked (Euc normal mix slice tens)
open LowerBounds.Reject.AnyLaw.Covariance (keyDist)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ}

/-- The material `E` with its part in `U` taken from `E'`, coefficient by coefficient. -/
def again (U : Submodule ℝ (Space M)) (E E' : Material R n M) : Material R n M := fun rk => mix U (E rk) (E' rk)

/-- A long vector, cut into one vector for each coefficient. -/
def rows (g : Euc (Fin M × (Fin R × Fin n))) : Material R n M := fun rk => slice rk g

instance : IsProbabilityMeasure (material R n M) := by unfold material; infer_instance

theorem measurable_again (U : Submodule ℝ (Space M)) :
    Measurable fun p : Material R n M × Material R n M => again U p.1 p.2 := by
  unfold again mix; fun_prop

theorem preserving_rows : MeasurePreserving rows (normal _) (material R n M) := by
  have h1 := Masked.map_rows (α := Fin M × (Fin R × Fin n)) (ι := Fin R × Fin n) (σ := Fin M) Prod.swap
    Prod.swap_injective fun _ => 1
  have h2 : Measurable fun (x : Fin R × Fin n → Fin M → ℝ) rk => (WithLp.toLp 2 (x rk) : Space M) :=
    measurable_pi_iff.2 fun rk => (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply rk)
  have h3 : Measurable fun (g : Euc (Fin M × (Fin R × Fin n))) (i : Fin R × Fin n) (c : Fin M) =>
      (1 : ℝ) * g (Prod.swap (i, c)) := by fun_prop
  have e : (rows : _ → Material R n M) = (fun x rk => WithLp.toLp 2 (x rk)) ∘ fun g i c => (1 : ℝ) * g (Prod.swap (i, c)) := by
    ext g rk k; simp [rows, Masked.slice_apply]
  refine ⟨e ▸ h2.comp h3, ?_⟩
  rw [e, ← Measure.map_map h2 h3, h1, Measure.pi_map_pi fun _ => (WithLp.measurable_toLp 2 _).aemeasurable]
  simp only [one_pow, Real.toNNReal_one, map_pi_eq_stdGaussian, material]

theorem rows_mix (U : Submodule ℝ (Space M)) (g g' : Euc (Fin M × (Fin R × Fin n))) :
    rows (mix (tens _ U) g g') = again U (rows g) (rows g') := by
  funext rk
  simp only [rows, again, mix, map_add, map_sub, Masked.slice_proj]

theorem preserving_again (U : Submodule ℝ (Space M)) :
    MeasurePreserving (fun p : Material R n M × Material R n M => again U p.1 p.2)
      ((material R n M).prod (material R n M)) (material R n M) := by
  have h := preserving_rows.comp (measurePreserving_fst.comp (Masked.preserving_mix (tens (Fin R × Fin n) U)))
  refine ⟨measurable_again U, ?_⟩
  rw [← (preserving_rows.prod preserving_rows).map_eq, Measure.map_map (measurable_again U)
    (preserving_rows.prod preserving_rows).measurable, ← h.map_eq]
  congr 1
  funext p
  exact (rows_mix U p.1 p.2).symm

theorem mix_le {U W : Submodule ℝ (Space M)} (h : U ≤ W) (x y y' : Space M) :
    mix U (mix W x y) y' = mix W x (mix U y y') := by
  have h1 : ∀ v, W.starProjection (U.starProjection v) = U.starProjection v := fun v =>
    Submodule.starProjection_eq_self_iff.2 (h (U.starProjection_apply_mem v))
  have h2 : ∀ v, U.starProjection (W.starProjection v) = U.starProjection v := fun v => by
    have : U.starProjection (v - W.starProjection v) = 0 :=
      (U.starProjection_apply_eq_zero_iff).2 (Submodule.orthogonal_le h (W.sub_starProjection_mem_orthogonal v))
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  simp only [mix, map_add, map_sub, h1, h2]
  abel

theorem again_le {U W : Submodule ℝ (Space M)} (h : U ≤ W) (E E' E'' : Material R n M) :
    again U (again W E E') E'' = again W E (again U E' E'') := funext fun _ => mix_le h _ _ _

theorem again_again (U : Submodule ℝ (Space M)) (E E' E'' : Material R n M) :
    again U (again U E E') E'' = again U E E'' := by
  funext rk
  have h1 : ∀ v, U.starProjection (U.starProjection v) = U.starProjection v := fun v =>
    Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem v)
  simp only [again, mix, map_add, map_sub, h1]
  abel

/-- A mean over the material and a second draw of its part in `U` may draw that part twice. -/
theorem lintegral_again (U : Submodule ℝ (Space M)) {F : Material R n M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ E, F E ∂material R n M = ∫⁻ E, ∫⁻ E', F (again U E E') ∂material R n M ∂material R n M := by
  rw [← (preserving_again U).lintegral_comp hF, lintegral_prod _ (by exact (hF.comp (measurable_again U)).aemeasurable)]

/-- A bound on the Gram matrix from below is a bound on the sum of the projections. -/
theorem frame_le {ω : Fin T → Space M} (h1 : ∀ j, ‖ω j‖ = 1) {lam : ℝ} (h0 : 0 < lam)
    (h : ∀ c : Fin T → ℝ, lam * ∑ j, c j ^ 2 ≤ ‖∑ j, c j • ω j‖ ^ 2) (x : Space M) :
    lam * ‖(Submodule.span ℝ (Set.range ω)).starProjection x‖ ^ 2 ≤ ∑ j, ‖(ℝ ∙ ω j).starProjection x‖ ^ 2 := by
  set v := (Submodule.span ℝ (Set.range ω)).starProjection x with hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((Submodule.span ℝ (Set.range ω)).starProjection_apply_mem x)
  rw [← hv] at hc
  have e : ∀ j, ‖(ℝ ∙ ω j).starProjection x‖ ^ 2 = ⟪ω j, x⟫_ℝ ^ 2 := fun j => by
    rw [Submodule.starProjection_unit_singleton ℝ (h1 j), norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs]
  have e2 : ‖v‖ ^ 2 = ∑ j, c j * ⟪ω j, x⟫_ℝ := by
    have : ⟪v, x - v⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ x)
      (Submodule.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at this
    rw [← this, ← hc, sum_inner]
    simp only [real_inner_smul_left]
  simp_rw [e]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ c fun j => ⟪ω j, x⟫_ℝ
  have hc' := h c
  rw [hc] at hc'
  rw [← e2] at cs
  have hs : 0 ≤ ∑ j, ⟪ω j, x⟫_ℝ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases (sq_nonneg ‖v‖).eq_or_lt with h2 | h2
  · rw [← h2, mul_zero]; exact hs
  · refine le_of_mul_le_mul_right ?_ h2
    nlinarith [mul_le_mul_of_nonneg_left cs h0.le, mul_le_mul_of_nonneg_right hc' hs]

/-- Drawing the part in the span of the `ω_j` again moves a function by at most `1 / lam` times what the single draws do. -/
theorem gap {ω : Fin T → Space M} (h1 : ∀ j, ‖ω j‖ = 1) {lam : ℝ} (h0 : 0 < lam)
    (h : ∀ c : Fin T → ℝ, lam * ∑ j, c j ^ 2 ≤ ‖∑ j, c j • ω j‖ ^ 2) {f : Material R n M → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (material R n M)) :
    ENNReal.ofReal lam * ∫⁻ E, ∫⁻ E', ENNReal.ofReal ((f E - f (again (Submodule.span ℝ (Set.range ω)) E E')) ^ 2)
        ∂material R n M ∂material R n M ≤
      ∑ j, ∫⁻ E, ∫⁻ E', ENNReal.ofReal ((f E - f (again (ℝ ∙ ω j) E E')) ^ 2) ∂material R n M ∂material R n M := by
  have e : ∀ U : Submodule ℝ (Space M), ∫⁻ E, ∫⁻ E', ENNReal.ofReal ((f E - f (again U E E')) ^ 2)
      ∂material R n M ∂material R n M = ∫⁻ g, ∫⁻ g', ENNReal.ofReal (((f ∘ rows) g - (f ∘ rows) (mix (tens _ U) g g')) ^ 2)
        ∂normal _ ∂normal _ := fun U => by
    have hm : Measurable fun p : Material R n M × Material R n M => ENNReal.ofReal ((f p.1 - f (again U p.1 p.2)) ^ 2) :=
      (((hf.comp measurable_fst).sub (hf.comp (measurable_again U))).pow_const 2).ennreal_ofReal
    rw [← preserving_rows.lintegral_comp hm.lintegral_prod_right']
    refine lintegral_congr fun g => ?_
    refine (preserving_rows.lintegral_comp (hm.comp measurable_prodMk_left)).symm.trans ?_
    simp only [Function.comp_apply, rows_mix]
  simp_rw [e]
  refine Masked.sweepGap_holds _ T (fun j => tens _ (ℝ ∙ ω j)) _ lam _ h0.le (fun j g hg => ?_) (fun g => ?_)
    (hf.comp preserving_rows.measurable) (hL.comp_measurePreserving preserving_rows)
  · refine Masked.mem_tens.2 fun c => ?_
    exact (Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self j))) (Masked.mem_tens.1 hg c)
  · simp_rw [Masked.norm_sq_slices, Masked.slice_proj]
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun c _ => frame_le h1 h0 h _

/-- The value of the material along `r ω` is a key part of deviations `r` times those of the material. -/
theorem preserving_along {ω : Space M} (h1 : ‖ω‖ = 1) (r : ℝ) (ρ : Fin R → ℝ) :
    MeasurePreserving (fun (E : Material R n M) (rk : Fin R × Fin n) => ρ rk.1 * ⟪r • ω, E rk⟫_ℝ) (material R n M)
      (keyDist n fun i => r * ρ i) := by
  refine measurePreserving_pi (f := fun (rk : Fin R × Fin n) (x : Space M) => ρ rk.1 * ⟪r • ω, x⟫_ℝ) _ _ fun rk =>
    ⟨by fun_prop, ?_⟩
  have := Masked.map_inner ((ρ rk.1 * r) • ω)
  simp only [real_inner_smul_left, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, mul_assoc] at this ⊢
  rw [this, mul_comm]

end LowerBounds.Reject.AnyLaw.Shares.Mix
