import LowerBounds.FewVectors.Proof.Count
import Mathlib.Analysis.Matrix.Order
/-! # A sharing from its products -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module Matrix WithLp
open scoped InnerProductSpace MatrixOrder

theorem design_holds : ClaimDesign := by
  intro N T m Φ p Γ G hT hN hm hΦ hp hΓ hd hG
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hΓ.nonneg
  have hB' : Γ = Bᵀ * B := hB
  let y : (Sets N m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Sets N m) :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ (B * G).mulVecLin
  have hy (f) : y f = toLp 2 (B *ᵥ G *ᵥ f) := by simp [y]
  let R : Submodule ℝ (Sets N m → ℝ) := LinearMap.range Γ.mulVecLin
  have back {f} (hf : f ∈ R) : Bᵀ *ᵥ B *ᵥ G *ᵥ f = f := by
    obtain ⟨w, rfl⟩ := hf
    simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← hB', hG]
  have len {f} (hf : f ∈ R) : ‖y f‖ ^ 2 = f ⬝ᵥ G *ᵥ f := by
    rw [← real_inner_self_eq_norm_sq, hy, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_mulVec, ← mulVec_transpose,
      back hf]
  have col (x) (v : Sets N m → ℝ) : ⟪toLp 2 fun k => B k x, toLp 2 v⟫_ℝ = (Bᵀ *ᵥ v) x := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
  have short (x) : ‖(toLp 2 fun k => B k x : EuclideanSpace ℝ (Sets N m))‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq, col]
    exact (hB' ▸ hd x :)
  have mem (S : Sets N T) (h) (hh : h ∈ S.1) : p S h ∈ Φ h ⊓ R := ⟨((hp S).1 h hh).1, ((hp S).1 h hh).2⟩
  let s : Sharing ℝ (EuclideanSpace ℝ (Sets N m)) N T :=
    ⟨y 1, fun h => (Φ h ⊓ R).map y, fun S h => y (p S h), fun S h hh => Submodule.mem_map_of_mem (mem S h hh),
      fun S => by rw [← map_sum, (hp S).2]⟩
  have one : (1 : Sets N m → ℝ) ∈ R := by
    obtain ⟨S⟩ := sets_nonempty hN
    rw [← (hp S).2]
    exact R.sum_mem fun h hh => (mem S h hh).2
  have hid : 1 ≤ s.hidden := s.le_hidden hN fun J hJ u hu => by
    let x : Sets N m := ⟨Jᶜ, by rw [card_compl, Fintype.card_fin]; omega⟩
    let ψ : EuclideanSpace ℝ (Sets N m) := toLp 2 fun k => B k x
    have le : (⨆ j ∈ J, s.held j) ≤ (ℝ ∙ ψ)ᗮ := iSup₂_le fun j hj => by
      rintro _ ⟨f, hf, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hy, col, back hf.2]
      exact hΦ j f hf.1 x (by simpa [x] using hj)
    have e : ⟪ψ, s.key - u⟫_ℝ = 1 := by
      rw [inner_sub_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 (le hu), sub_zero]
      exact (congrArg _ (hy 1)).trans ((col x _).trans (congrFun (back one) x))
    have := real_inner_le_norm ψ (s.key - u)
    nlinarith [short x, norm_nonneg (s.key - u), norm_nonneg ψ]
  refine ⟨s, hid, fun h => (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono inf_le_left),
    fun S h hh => len (mem S h hh).2, ?_⟩
  have e : s.longest = ⨆ S : Sets N T, (∑ h ∈ S.1, p S h ⬝ᵥ G *ᵥ p S h) / T :=
    iSup_congr fun S => congrArg (· / (T : ℝ)) (sum_congr rfl fun h hh => len (mem S h hh).2)
  rw [← e]
  exact div_le_self (Real.iSup_nonneg fun S => by positivity) (one_le_pow₀ hid)

end LowerBounds.FewVectors
