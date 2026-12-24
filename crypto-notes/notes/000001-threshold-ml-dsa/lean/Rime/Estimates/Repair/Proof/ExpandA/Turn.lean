import Rime.Estimates.Proof.ExpandA.Turn
import Rime.Estimates.Repair.Proof.ExpandA.Plan
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
open Classical Function Shared.Games Common
export Rime.Estimates.Wide (going keeps_bind going_x)
theorem commutes : Commutes := by
  intro G T C A
  funext i
  suffices h : ∀ (p : Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)) t (u : Spot → Option Full) e, going (Whole.toTyped C false)
      (going (narrow (Party G → Option G.W.identity.VK) Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A) p () u) () t =
      going (toMat T) (going (toWide C) p () e) () u from h (A i) _ _ _
  intro p t u e
  induction p generalizing u with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b u)
  | ask x k ih =>
    rcases x with p | ⟨(y | rho) | ⟨x, h⟩, ok⟩
    · refine (congrArg (going (Whole.toTyped C false) · () t) (going_x p k u)).trans
        (Eq.trans ?_ (going_x p (fun a => going (toWide C) (k a) () e) u).symm)
      refine congrArg (Prog.ask _) (funext fun a => ?_)
      cases u p with
      | some s => exact ih _ u
      | none => exact congrArg (Prog.draw _) (funext fun s => ih _ _)
    · exact congrArg (Prog.ask _) (funext fun a => ih _ u)
    · exact (ok rho rfl).elim
    · exact congrArg (Prog.ask _) (funext fun a => ih _ u)
end Rime.Estimates.Repair.Wide
