import Sylvanite.Proof.Defs.Math.Ind.HolderLaws
import Sylvanite.Spec.Ind.Holder
/-!
Lemmas on the holder: a job at a client's own phase and count leaves the state unchanged (`job_self`), and `unit_ite`
turns an `if` on `isSome` back into the option.
-/
namespace Sylvanite.Ind.Holder
open Final Final.Model Function

section
variable {α κ : Type} (s : Held α κ)
theorem job_self (c) : s.job c (s.phase c) (c ∈ s.counted) = s := by
  ext k <;> simp +contextual
end

@[simp] theorem unit_ite (a : Option Unit) : (if a.isSome then some () else none) = a := by cases a <;> rfl

end Sylvanite.Ind.Holder
