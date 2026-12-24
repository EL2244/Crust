import Refine.Flat.Proof.Steps
/-! # The place of the range in a loop that carries the reader -/
namespace Refine.Flat.Code
open Refine.Flat

abbrev put2 (S₁ S₂ : Type) := Packing.last2 S₁ S₂
abbrev put3 (S₁ S₂ S₃ : Type) := Packing.last3 S₁ S₂ S₃
abbrev put4 (S₁ S₂ S₃ S₄ : Type) := Packing.last4 S₁ S₂ S₃ S₄
abbrev put5 (S₁ S₂ S₃ S₄ S₅ : Type) := Packing.last5 S₁ S₂ S₃ S₄ S₅

end Refine.Flat.Code
