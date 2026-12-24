import Moulin.JFaceDef
import SpongeJoin.Tied
/-! What depends on ML-KEM or on the pad in Moulin/JFaceDef, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open E2E E2E.RO Fields MM Spec Classical
variable [Kit]
noncomputable section

variable (U : Setup)

variable (o : Ops)
def after (P : SP) (l : List Call) : SP := l.foldl (fun P c => (call o U P c.e c.inp c.msg).2.1) P
def logged (P : SP) : List Call → List REv
  | [] => []
  | c :: l => logOf o P c.e c.inp c.msg (call o U P c.e c.inp c.msg) ++ logged (call o U P c.e c.inp c.msg).2.1 l
/-- All calls count. -/
def Loud (P : SP) : List Call → Prop
  | [] => True
  | c :: l => c.Counts (outOf (call o U P c.e c.inp c.msg).1 ≠ []) ∧ Loud (call o U P c.e c.inp c.msg).2.1 l
end
end Threshold.Moulin.Ora
