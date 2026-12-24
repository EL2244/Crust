import Common.Hops.Proof.ExpandA.Carry
import Common.Hops.Proof.ExpandA.Hide
import Common.Hops.Proof.ExpandA.Shape
import Common.Hops.Proof.Tools
/-! # The steps, for proofs that pass the tools on as a hypothesis -/
namespace Common.ExpandA.Bundled
open Hop (Tools)
theorem swaps (_ : Tools) : Swaps := Swap.swaps
theorem exact (_ : Tools) : Exact := Swap.exact
theorem hides (_ : Tools) : type_of% Short.hides := Short.hides
theorem passing (_ : Tools) : Passes ∧ True := ⟨ExpandA.passing, trivial⟩
theorem full_pos {I Q α : Type} {R : Q → Type} (_ : Tools) : type_of% (@Swap.full_pos I Q α R) := Swap.full_pos
theorem lifted {I Q α : Type} {R : Q → Type} (_ : Tools) : type_of% (@Swap.lifted I Q α R) := @Swap.lifted I Q α R
end Common.ExpandA.Bundled
