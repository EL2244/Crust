import LedgerRules.EndedSlotLaws
import LedgerRules.NodeCore
import LedgerRules.ServiceAsks
import Lean
/-! On an order with ends a core on the ended slot IS the core on the slot. -/
namespace LedgerRules.ChainCircuits
open Lean Meta Elab Tactic in
/-- unfolds, on the left, every definition that takes the ended slot; the kernel checks the step -/
local elab "open_end" : tactic => do
  let g ← getMainGoal
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | failure
  let env ← getEnv
  let a ← Core.transform a (pre := fun e => do
    let e := e.headBeta
    let .const c us := e.getAppFn | return .continue e
    unless e.getAppArgs.any (·.isAppOf ``Hist.ended) do return .continue e
    if let some p := env.getProjectionFnInfo? c then
      let as := e.getAppArgs
      let v := ((← instantiateValueLevelParams (← getConstInfo ``Hist.ended) []).beta as[0]!.getAppArgs)
      return .visit ((v.getArg! p.i).beta as[1:])
    return .visit ((← instantiateValueLevelParams (← getConstInfo c) us).beta e.getAppArgs))
  replaceMainGoal [← g.replaceTargetDefEq (← mkEq a b)]
local elab "krefl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, _, b) := (← Lean.instantiateMVars (← g.getType)).eq? | failure
  g.assign (← Lean.Meta.mkEqRefl b)
variable {W : Type} [DecidableEq W] {o : Ops W} (P : Par) (Hs : Hist) (em : Bool) (t : StrictTotal o.lt) (e : Ends o)
include t e
theorem coreV_end : coreV o P em Hs.ended (fun _ => 0) (arch o P _) = coreV o P em Hs (fun _ => 0) (arch o P _) := by
  obtain ⟨x, y⟩ := ended_same t e
  open_end; rw [x, y]; krefl
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.coreV_end
