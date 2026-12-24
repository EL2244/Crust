import MoulinHelped.Algorithms.Fronts.Proof.Count
/-! # The solvers behind any layer in front of the wire: the theorems -/
namespace MoulinHelped.Algorithms
open Common Moulin.Proof MoulinHelped.UniformRelay MoulinMajority
local instance : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
theorem behind_any_front : WireBehindFronts ∧ LightBehindFronts ∧ OneKeyBehindFronts :=
  have none {Q : Type} {R : Q → Type} : Hop.Small (fun _ => false) R := ⟨0, fun _ h => nomatch h⟩
  ⟨fun G k hk => let ⟨_, a, b, c⟩ := claims.2.1 G k hk
    ⟨fun κ all => ⟨behind_fronts (Hop.small_const Out) (a κ all).1, behind_fronts (Hop.small_const Out) (a κ all).2⟩,
      fun κ => ⟨behind_fronts none (b κ).1, behind_fronts (Hop.small_const Out) (b κ).2⟩, fun α last h => behind_fronts none (c α last h)⟩,
    fun G k κ hk => let ⟨a, b, c⟩ := overLightSimulator G k κ hk
    ⟨fun all => ⟨behind_fronts (Hop.small_const Out) (a all).1, behind_fronts (Hop.small_const Out) (a all).2⟩,
      behind_fronts none b, behind_fronts (Hop.small_const Out) c⟩,
    fun _ _ m h _ last hk l => behind_fronts none (one_key hk m h last l)⟩
theorem stored_shares : StoredShares := storedShares
end MoulinHelped.Algorithms
