import LowerBounds.FewVectors.Proof.Vectors
import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! # The parts of the key that the coalitions lack, filled up by one new coordinate -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module RCLike
open scoped InnerProductSpace

variable {𝕜 E E' : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup E']
  [InnerProductSpace 𝕜 E'] {N T m : ℕ}

namespace Sharing
variable (s : Sharing 𝕜 E N T)

/-- The sharing, moved into a larger space. -/
def map (f : E →ₗᵢ[𝕜] E') : Sharing 𝕜 E' N T :=
  ⟨f s.key, fun h => (s.held h).map f.toLinearMap, fun S h => f (s.part S h),
    fun S h hh => Submodule.mem_map_of_mem (s.part_held S h hh), fun S => by rw [← map_sum, s.sum_part]⟩

theorem hidden_map (hN : T ≤ N) (f : E →ₗᵢ[𝕜] E') : s.hidden ≤ (s.map f).hidden :=
  (s.map f).le_hidden hN fun J hJ u hu => by
    have e : (⨆ j ∈ J, (s.map f).held j) = (⨆ j ∈ J, s.held j).map f.toLinearMap := by
      simp only [map, Submodule.map_iSup]
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 (e ▸ hu)
    have := s.hidden_le hJ hv
    rwa [← f.norm_map, map_sub] at this

variable [FiniteDimensional 𝕜 E]

/-- The part of the key that a coalition lacks, scaled. -/
theorem exists_lack (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) {r : ℝ} (h0 : 0 < r) (hr : r ≤ s.hidden) :
    ∃ ψ : Finset (Fin N) → E, ∀ x, #x = m → ‖ψ x‖ ≤ 1 ∧ (∀ j ∉ x, ψ x ∈ (s.held j)ᗮ) ∧ ψ x ∈ ⨆ h, s.held h ∧
      ⟪ψ x, s.key⟫_𝕜 = r := by
  let V (x : Finset (Fin N)) : Submodule 𝕜 E := ⨆ j ∈ xᶜ, s.held j
  let a (x : Finset (Fin N)) : E := s.key - (V x).starProjection s.key
  refine ⟨fun x => ((r / ‖a x‖ ^ 2 : ℝ) : 𝕜) • a x, fun x hx => ?_⟩
  have h1 : r ≤ ‖a x‖ := hr.trans (s.hidden_le (by rw [card_compl, Fintype.card_fin]; omega)
    ((V x).starProjection_apply_mem _))
  have h2 : 0 < ‖a x‖ := h0.trans_le h1
  have h3 : a x ∈ (V x)ᗮ := (V x).sub_starProjection_mem_orthogonal _
  refine ⟨?_, fun j hj => Submodule.smul_mem _ _ (Submodule.orthogonal_le (le_iSup₂_of_le j (mem_compl.2 hj) le_rfl) h3),
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (s.key_mem hN)
      (iSup₂_le (fun j _ => le_iSup s.held j) ((V x).starProjection_apply_mem _))), ?_⟩
  · rw [norm_smul, norm_ofReal, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  · have e : ⟪a x, s.key⟫_𝕜 = ((‖a x‖ ^ 2 : ℝ) : 𝕜) := by
      have z := Submodule.inner_left_of_mem_orthogonal ((V x).starProjection_apply_mem s.key) h3
      rw [ofReal_pow, ← inner_self_eq_norm_sq_to_K]
      conv_rhs => rw [show a x = s.key - (V x).starProjection s.key from rfl, inner_sub_right]
      rw [z, sub_zero]
    rw [inner_smul_left, conj_ofReal, e, ← ofReal_mul, div_mul_cancel₀ _ (by positivity)]

/-- One new coordinate fills these vectors up to length 1. -/
theorem exists_fill (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) {r : ℝ} (h0 : 0 < r) (hr : r ≤ s.hidden) :
    ∃ (f : E →ₗᵢ[𝕜] WithLp 2 (E × 𝕜)) (e : WithLp 2 (E × 𝕜)) (ψ : Finset (Fin N) → WithLp 2 (E × 𝕜)), ∀ x, #x = m →
      ‖ψ x‖ = 1 ∧ (∀ j ∉ x, ψ x ∈ ((s.map f).held j)ᗮ) ∧ ψ x ∈ (⨆ h, (s.map f).held h) ⊔ 𝕜 ∙ e ∧
        ⟪ψ x, (s.map f).key⟫_𝕜 = r := by
  obtain ⟨ψ, hψ⟩ := s.exists_lack hT hN hm h0 hr
  let f : E →ₗᵢ[𝕜] WithLp 2 (E × 𝕜) :=
    ⟨(WithLp.linearEquiv 2 𝕜 (E × 𝕜)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E 𝕜, WithLp.norm_toLp_fst 2 E 𝕜⟩
  have hf (v : E) : f v = WithLp.toLp 2 (v, 0) := rfl
  refine ⟨f, WithLp.toLp 2 (0, 1), fun x => WithLp.toLp 2 (ψ x, ((√(1 - ‖ψ x‖ ^ 2) : ℝ) : 𝕜)), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hψ x hx
  refine ⟨?_, fun j hj => ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h1))]
  · rintro _ ⟨v, hv, rfl⟩
    simpa [hf] using h2 j hj v hv
  · have e : (⨆ h, (s.map f).held h) = (⨆ h, s.held h).map f.toLinearMap := by simp only [map, Submodule.map_iSup]
    rw [e]
    refine Submodule.mem_sup.2 ⟨f (ψ x), Submodule.mem_map_of_mem h3, _,
      Submodule.mem_span_singleton.2 ⟨((√(1 - ‖ψ x‖ ^ 2) : ℝ) : 𝕜), rfl⟩, ?_⟩
    simp [hf, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  · simpa [map, hf] using h4

end Sharing

/-- **Witness.** Each sharing that hides its key lies, with the same lengths, in a space of one more coordinate `e`, where
vectors of length 1 meet `Lacks` and have the product `hidden` with the key. With `hidden` scaled to 1, these are the parts of
the key that the coalitions lack, over their squared lengths, filled up along `e`. -/
theorem Witness.filled [FiniteDimensional 𝕜 E] (s : Sharing 𝕜 E N T) (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1)
    (h0 : 0 < s.hidden) : ∃ (f : E →ₗᵢ[𝕜] WithLp 2 (E × 𝕜)) (s' : Sharing 𝕜 (WithLp 2 (E × 𝕜)) N T) (e : _) (ψ : Sets N m → _),
      s'.key = f s.key ∧ (∀ h, s'.held h = (s.held h).map f.toLinearMap) ∧ (∀ S h, s'.part S h = f (s.part S h)) ∧
        0 < s'.hidden ∧ s'.Lacks e ψ ∧ ∀ x, ‖ψ x‖ = 1 ∧ ⟪ψ x, s'.key⟫_𝕜 = s.hidden := by
  obtain ⟨f, e, ψ, hψ⟩ := s.exists_fill hT hN hm h0 le_rfl
  exact ⟨f, s.map f, e, fun x => ψ x.1, rfl, fun _ => rfl, fun _ _ => rfl, h0.trans_le (s.hidden_map hN f),
    fun x => ⟨(hψ x.1 x.2).1.le, (hψ x.1 x.2).2.1, (hψ x.1 x.2).2.2.1⟩, fun x => ⟨(hψ x.1 x.2).1, (hψ x.1 x.2).2.2.2⟩⟩

end LowerBounds.FewVectors
