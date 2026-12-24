import Rime.Estimates.Proof.ExpandA.Plan
import Rime.Estimates.Proof.HashBytes.Base
import Rime.Estimates.Proof.HashBytes.Game
import Rime.Estimates.Proof.Rest
open Common.Hop
noncomputable section
namespace Rime.Estimates.Wide.Slot
open Classical Function Shared.Games Common
variable {β Z : Type} {V : Z → Type}
def sortedB (L : ℕ) : (z : Whole.Hash) → Prog (Key ⊕ Whole.Hash) (Apart (Whole.Hash.Ans L)) (z.Ans L)
  | .a rho => .ask (.inl rho) .ret | .o y => .ask (.inr (.o y)) .ret
theorem back (p : Prog Z V β) : raise (lower p) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
end Rime.Estimates.Wide.Slot
