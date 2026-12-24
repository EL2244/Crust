import Sylvanite.Spec.Lemmas.Math.Projection.Main
import Sylvanite.Spec.Oracle
/-! # The projection lemma in the integer form the verifier checks -/

namespace Sylvanite.Math.Projection
open Real Finset

theorem Sound.projection {κ ι Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype Ω] {e : Ω → ℤ} {lam q B2 T2 : ℕ} (h : Sound (Fintype.card κ) lam q B2 T2)
    (he : IsBin1 e) (s : ι → ZMod q) (hs : (B2 : ℤ) ≤ normSq s) (y : κ → ZMod q) :
    prob (fun ρ : κ → ι → Ω => ∃ z : κ → ℤ,
        (∀ i, (z i : ZMod q) = project e ρ s y i) ∧ ∑ i, z i ^ 2 ≤ T2) ≤ ((2 : ℝ) ^ lam)⁻¹ := by
  obtain ⟨c, x, hv, hB, hq, hT⟩ := h
  exact masked_projection he hv hB hq hT s hs y

/-- The difference of two uniform bits is a Bin_1 entry. -/
theorem isBin1_bits : IsBin1 fun b : Bool × Bool => (b.1.toNat : ℤ) - b.2.toNat :=
  ⟨inferInstance, by decide, by decide, by decide⟩

end Sylvanite.Math.Projection
