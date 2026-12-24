import LowerBounds.Reject.Rests.Proof.Turn
/-! # Rows of a vector, and the variance against resampling of single rows -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked
open scoped ENNReal NNReal InnerProductSpace

namespace Anova
variable {T : ℕ} {σ : Type} [Fintype σ]

/-- The vector with the rows outside `A` set to zero. -/
def keepRows (A : Finset (Fin T)) (z : Euc (Fin T × σ)) : Euc (Fin T × σ) :=
  WithLp.toLp 2 fun q => if q.1 ∈ A then z q else 0

theorem proj_rows (A : Finset (Fin T)) (z : Euc (Fin T × σ)) : (rows σ A).starProjection z = keepRows A z := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (fun q hq => if_neg hq) ((Submodule.mem_orthogonal _ _).2 fun u hu => ?_)
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun q _ => ?_
  by_cases hq : q.1 ∈ A
  · simp [keepRows, hq]
  · simp [hu q hq]

theorem proj_perp (A : Finset (Fin T)) (z : Euc (Fin T × σ)) : (rows σ Aᶜ)ᗮ.starProjection z = keepRows A z := by
  rw [Submodule.starProjection_orthogonal_val, proj_rows]
  ext q
  by_cases hq : q.1 ∈ A <;> simp [keepRows, hq]

theorem inner_rows (a b : Euc (Fin T × σ)) : ⟪a, b⟫_ℝ = ∑ h, ⟪row h a, row h b⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, row]

theorem norm_sq_rows (a : Euc (Fin T × σ)) : ‖a‖ ^ 2 = ∑ h, ‖row h a‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_rows a a]

omit [Fintype σ] in
theorem row_keep (A : Finset (Fin T)) (z : Euc (Fin T × σ)) (h : Fin T) :
    row h (keepRows A z) = if h ∈ A then row h z else 0 := by
  ext c
  by_cases hh : h ∈ A <;> simp [row, keepRows, hh]

theorem inner_keep (A : Finset (Fin T)) (a b : Euc (Fin T × σ)) :
    ⟪keepRows A a, keepRows A b⟫_ℝ = ∑ h ∈ A, ⟪row h a, row h b⟫_ℝ := by
  rw [inner_rows, ← univ_inter A, ← sum_ite_mem]
  refine sum_congr rfl fun h _ => ?_
  by_cases hh : h ∈ A <;> simp [row_keep, hh]

theorem mix_none (x y : Euc (Fin T × σ)) : mix (rows σ univᶜ) x y = x := by
  ext q; simp [mix, proj_rows, keepRows]

theorem mix_all (x y : Euc (Fin T × σ)) : mix (rows σ ∅ᶜ) x y = y := by
  ext q; simp [mix, proj_rows, keepRows]

end Anova

/-- The inequality of Efron and Stein for the rows of a normal vector. -/
theorem var_le_moved {T : ℕ} {σ : Type} [Fintype σ] {f : Euc (Fin T × σ) → ℝ} (hm : Measurable f)
    (hf : MemLp f 2 (normal _)) :
    2 * ∫⁻ z, ENNReal.ofReal ((f z - ∫ y, f y ∂normal _) ^ 2) ∂normal _ ≤ ∑ h, moved (rows σ {h}) f := by
  have := sweepGap_holds (Fin T × σ) T (fun h => rows σ {h}) (rows σ ∅ᶜ) 1 f zero_le_one (fun h z _ q hq => by simp at hq)
    (fun x => by
      simp only [Anova.proj_rows, ← real_inner_self_eq_norm_sq, Anova.inner_keep, sum_singleton, compl_empty, one_mul, le_refl])
    hm hf
  simp only [Anova.mix_all, ENNReal.ofReal_one, one_mul] at this
  refine le_trans (le_of_eq ?_) this
  have h2 : MemLp (fun z => f z - ∫ y, f y ∂normal _) 2 (normal _) := hf.sub (memLp_const _)
  rw [Early.pairs _ hf, lintegral_sq h2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ← variance_eq_integral hm.aemeasurable, variance_eq_sub hf]
  rfl

end LowerBounds.Reject.Rests
