import Common.Hops.Proof.LawVia
import Rime.Estimates.Proof.HashBytes.Base
import Rime.Estimates.Proof.HashBytes.Game
noncomputable section
namespace Rime.Estimates.Whole
open Classical Function Shared.Games Common Rime.Estimates.Encoding
variable {α : Type}
theorem via_twice {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (r : (x : Q) → Prog Q' R' (R x))
    (r' : (y : Q') → Prog Z V (R' y)) (p : Prog Q R α) : (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
def toPaired : Hash → Key ⊕ Bytes | .o y => .inr y | .a rho => .inl rho
end Rime.Estimates.Whole
