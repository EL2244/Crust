import Gen.Asm.Files
/-! # All assembly is read under the observer of the claims -/
namespace PQ
open Isa.Core

def watches (p : Program) : Bool := p.code.all fun i => i.sees == observer && !i.forPublic && !(i.mn matches .micro _)

theorem watches_iff {p : Program} : watches p = true ↔ Watched p := by
  simp only [watches, Watched, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc]
  refine forall₂_congr fun i _ => and_congr_right' (and_congr_right' ?_)
  cases i.mn <;> simp

theorem Top.watched : ∀ p ∈ Top.x86Files ++ Top.a64Files, Watched p := fun p h =>
  watches_iff.1 (List.all_eq_true.1 (by decide +kernel : (Top.x86Files ++ Top.a64Files).all watches = true) p h)

end PQ
