import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundJoin
import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundMix
/-! # One transcript and one tuple of responses -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Mix
open MeasureTheory ProbabilityTheory Finset Real Function
open scoped ENNReal NNReal

variable {T R n M : ℕ}

/-- The factor `N j` alone reads the material along `ω j`. The mean of the product is bounded through the weighted means,
given the material off the span of the `ω j`, and through what single new draws move the root of the product. -/
theorem at_point {ω : Fin T → Space M} (h1 : ∀ j, ‖ω j‖ = 1) {lam : ℝ} (h0 : 0 < lam)
    (hgap : ∀ c : Fin T → ℝ, lam * ∑ j, c j ^ 2 ≤ ‖∑ j, c j • ω j‖ ^ 2) {N : Fin T → Material R n M → ℝ≥0}
    (hN : ∀ i, Measurable (N i)) (hi : ∀ j i, i ≠ j → ∀ E y, N i (again (ℝ ∙ ω j) E y) = N i E) (a : ℝ≥0) {δ x η : ℝ}
    {w : Fin T → Material R n M → Material R n M → ℝ≥0} (hw : ∀ j, Measurable (uncurry (w j)))
    (hw1 : ∀ j E, Weight (material R n M) δ (w j E)) (hδ : 0 < δ) (hx : 0 < T → 0 < x ∧ x < 1) (hx0 : 0 ≤ x) (hη : 0 < η)
    (hη1 : η < 1) (fin : ∫⁻ E, (a * ∏ i, N i E : ℝ≥0) ∂material R n M ≠ ∞) :
    ∫⁻ E, (a * ∏ i, N i E : ℝ≥0) ∂material R n M ≤ ENNReal.ofReal (((1 + η) / (1 - η)) ^ (2 * T) / (1 - x) ^ T) * a *
        ∫⁻ E, ∏ j, ∫⁻ u, ∫⁻ y, w j (again (Submodule.span ℝ (Set.range ω)) E u) y *
          N j (again (ℝ ∙ ω j) (again (Submodule.span ℝ (Set.range ω)) E u) y)
            ∂material R n M ∂material R n M ∂material R n M +
      ENNReal.ofReal ((1 + T * (T + 1) / η ^ 2) / 2 / lam + T * ((1 + 1 / √δ) ^ 2 / x) / (1 - η) ^ 2 / 2) *
        ∑ j, ∫⁻ E, ∫⁻ y, ENNReal.ofReal ((√((a * ∏ i, N i E : ℝ≥0) : ℝ) -
          √((a * ∏ i, N i (again (ℝ ∙ ω j) E y) : ℝ≥0) : ℝ)) ^ 2) ∂material R n M ∂material R n M := by
  set W := Submodule.span ℝ (Set.range ω)
  have hle : ∀ j, (ℝ ∙ ω j) ≤ W := fun j => Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self j))
  let Ψ : Material R n M → ℝ := fun E => √((a * ∏ i, N i E : ℝ≥0) : ℝ)
  have mF : Measurable fun E => (a * ∏ i, N i E : ℝ≥0) := measurable_const.mul (Finset.measurable_prod _ fun i _ => hN i)
  have mΨ : Measurable Ψ := mF.coe_nnreal_real.sqrt
  have hL : MemLp Ψ 2 (material R n M) := Join.memLp_of _ mΨ (by
    simpa only [Ψ, sq_sqrt (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal] using fin)
  have mU : ∀ U : Submodule ℝ (Space M), Measurable fun E => ∫⁻ y, ENNReal.ofReal ((Ψ E - Ψ (again U E y)) ^ 2) ∂material R n M :=
    fun U => (((mΨ.comp measurable_fst).sub (mΨ.comp (measurable_again U))).pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have mW : ∀ {φ : Material R n M → ℝ≥0∞}, Measurable φ → Measurable fun E => ∫⁻ u, φ (again W E u) ∂material R n M :=
    fun hφ => (hφ.comp (measurable_again W)).lintegral_prod_right'
  rw [lintegral_again W mF.coe_nnreal_ennreal] at fin ⊢
  have step := lintegral_mono_ae ((ae_lt_top (mW mF.coe_nnreal_ennreal) fin).mono fun E hE =>
    Join.join (material R n M) (r := fun j => again (ℝ ∙ ω j)) (fun j => preserving_again _) (fun j => again_again _)
      (n := fun i u => N i (again W E u)) (fun i => (hN i).comp ((measurable_again W).comp measurable_prodMk_left))
      (fun j i h u y => by rw [← again_le (hle j), hi j i h]) a (x := x) (w := fun j u => w j (again W E u))
      (fun j => (hw j).comp ((((measurable_again W).comp measurable_prodMk_left).comp measurable_fst).prodMk measurable_snd))
      (fun j u => hw1 j _) hδ hx hη hη1 hE.ne (Ψ := fun u => Ψ (again W E u)) fun _ => rfl)
  refine step.trans ?_
  have e1 : ∀ j E u y, again W E (again (ℝ ∙ ω j) u y) = again (ℝ ∙ ω j) (again W E u) y := fun j E u y =>
    (again_le (R := R) (n := n) (hle j) E u y).symm
  have e2 : ∀ E, ∫⁻ u, ∫⁻ y, ENNReal.ofReal ((Ψ (again W E u) - Ψ (again W E y)) ^ 2) ∂material R n M ∂material R n M =
      ∫⁻ u, ∫⁻ y, ENNReal.ofReal ((Ψ (again W E u) - Ψ (again W (again W E u) y)) ^ 2) ∂material R n M ∂material R n M :=
    fun E => by simp only [again_again]
  simp only [e1, e2]
  rw [lintegral_add_right _ ((Finset.measurable_sum _ fun j _ => mW (mU _)).const_mul _),
    lintegral_add_right _ ((mW (mU W)).const_mul _), lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => mW (mU _), ← lintegral_again W (mU W),
    add_assoc, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  simp_rw [fun j => (lintegral_again W (mU (ℝ ∙ ω j))).symm]
  refine add_le_add_right (add_le_add_left ?_ _) _
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (gap h1 h0 hgap mΨ hL) _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ h0.ne']

end LowerBounds.Reject.AnyLaw.Shares.Mix
