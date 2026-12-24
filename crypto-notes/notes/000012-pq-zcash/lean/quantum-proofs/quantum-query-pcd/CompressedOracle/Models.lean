import CompressedOracle.Polynomials
import QueryPcdStatements
/-! The pictures of the two models. -/
open Finset Classical Module MvPolynomial LowDegreeOracle QueryPcdResults
noncomputable section
namespace QueryPcd
variable (K σ A : Type) [Field K] [Fintype K] [Fintype σ] [Fintype A]
theorem char_exists : ∃ θ : AddChar K ℂ, θ ≠ 1 :=
  let ⟨θ, h⟩ := (AddChar.exists_apply_ne_zero (a := (1 : K))).2 one_ne_zero
  ⟨θ, fun e => h (by rw [e]; rfl)⟩
/-- individual degree d ≥ 4, ι = 1, any n₀ -/
def picInd {d : ℕ} (hd : 4 ≤ d) (n0 : ℕ) :=
  polyPic ((locator_individual K σ (A → K) hd).choose_spec.choose_spec n0) (mem_indiv.2 fun i => by simp) (char_exists K).choose_spec le_rfl
/-- total degree D ≥ m + 2δ + δ', ι = 2, n₀ < 2^(δ-1) -/
def picTot {D δ δ' n0 : ℕ} (hD : Fintype.card σ + 2 * δ + δ' ≤ D) (hn : 2 * n0 < 2 ^ δ) :=
  polyPic (locator_total K σ (A → K) hD hn).choose_spec.choose_spec ((mem_restrictTotalDegree _ _ _).2 (by simp))
    (char_exists K).choose_spec one_le_two
/-- A cube point of the format that the picture's R' holds is one that the classical R' holds. -/
theorem locR_bits {K σ W : Type} [Field K] [Fintype σ] [Fintype W] (V' : Submodule K (MvPolynomial σ K)) (bits : W → σ → Bool) (J w)
    (h : bits w ∈ locR V' (pt K) J) : w ∈ locR V' (fun w => pt K (bits w)) J := by
  simp only [locR, mem_filter, mem_univ, true_and] at h ⊢
  refine h.imp id fun b => Submodule.span_mono (fun x hx => ?_) b
  simp only [coe_image, coe_filter, Set.mem_image, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨z, ⟨a, c⟩, e⟩ := hx
  exact ⟨z, ⟨a, fun x => c _⟩, e⟩
end QueryPcd
