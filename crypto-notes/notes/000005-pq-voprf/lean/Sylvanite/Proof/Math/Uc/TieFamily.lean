import Sylvanite.Proof.Math.Uc.Tie
/-!
The real world of code that computes the hash function, averaged over a family of functions under which it refines a
scheme.
-/
open ENNReal MeasureTheory
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {H : ∀ q, R q} {Leak Leak' α : Type}
  {free : Q → Prop} {S S' : Scheme Q R Leak}

section family
variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (N : M.Slices)
  {T : (∀ q, R q) → Scheme Q R Leak} (ρ : ∀ H, (T H).Refines S' H)
include ρ

/-- Code that computes the hash function: its real world, averaged over the function. -/
theorem real_family (lim) (Z : Env M free Leak α) (a : α) :
    mean (fun H => real (M := N.slice H) (T H) lim Z a) = real S' lim Z a := by
  rw [real, ← N.mean_apply]
  refine mean_congr fun H => ?_
  rw [real_refines (ρ H) (N.fixed H), real, serve_re (M := M)]

end family

end Sylvanite.Final.Uc
