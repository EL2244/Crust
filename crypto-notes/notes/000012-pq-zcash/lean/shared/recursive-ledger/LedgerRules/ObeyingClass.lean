import LedgerRules.HostileObjects
/-! The class of active runs on which the machine follows the design's ledger: a test on events. -/
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
variable (g : CoreLeakView.Dial)
/-- a note in a form of the coalition: an honest plan made and named it, or it has no account's key and no honest class -/
def nameOk (n : INote) : Bool := n.ref.isSome && n.src.isSome || n.owner.isNone && n.clsRef.isNone
/-- s: the ledger before the event. No block repeats a sibling; a body met twice by a stranger at one height has one anchor; the inputs of a job lie under its anchor; a note that asks is born. -/
def obE (s : CoreLeakView.S) : Ev → Bool
  | e@(.block b _ _ _ fs _ true) => CoreLeakView.cls (CoreLeakView.lowerEv g s e) b == b && fs.all fun f => (f.ins ++ f.outs ++ f.chg).all nameOk
  | .agg _ _ tip op args true => args.all fun u => (CoreLeakView.ents s u).all fun y => (CoreLeakView.ents s u ++ aggL s tip op args).all fun z =>
      !CoreLeakView.same y.1 z.1 || CoreLeakView.ht s y.2 != CoreLeakView.ht s z.2 || y.2 == z.2
  | .job r _ _ a _ => (s.t.plan r).q.acts.all fun y => !y.spend || s.t.born a y.n != []
  | .ask _ _ tip n _ _ true => s.t.born tip (CoreLeakView.ref s n).1 != []
  | _ => true
/-- its part on names -/
def obN : Ev → Bool | .block _ _ _ _ fs _ true => fs.all fun f => (f.ins ++ f.outs ++ f.chg).all nameOk | _ => true
/-- newest first -/
def obv : List Ev → Bool | [] => true | e :: l => obE g (CoreLeakView.run g l.reverse) e && obv l
def inAct (x : List Ev) : Bool := PostAnswers.actv g x.reverse && obv g x.reverse && CoreLeakView.agrees g x
end LedgerRules.Criterion.CoalitionObjects
