import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Proof.Game.Sessions.Down
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Game.LiftTree
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted
variable {O I Q α σ : Type} {R : Q → Type}

theorem run_rename {Q' : Type} (R' : Q' → Type) (e : Q → Q') (back : (x : Q) → R' (e x) → R x) (B : I → Prog Q R α) (i) :
    (rename R' e back).run B i = (B i).via fun x => .ask (e x) fun r => .ret (back x r) := by
  refine (aside_strip _ _).trans ?_
  show Prog.via strip ((B i).serve (rename (I := I) (α := α) R' e back).host () >>= fun r => pure r.1) = _
  generalize B i = p
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih _)

end Rime.BoundSessions.Model
