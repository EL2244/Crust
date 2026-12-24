import LedgerRules.CoreGame
import LedgerRules.GameMeaning
/-! Own layout: the ideal execution X* in which outputs to the change key are folded into the change note. -/
namespace LedgerRules.Own
open LedgerRules.ChainCircuits
variable (P : Par)
/-- the outputs of a request that stay actions -/
def kept : Ev → List Nat
  | .plan _ _ _ ins outs _ cap chg _ _ _ hk _ _ =>
    let same (i : Nat) : Bool := (outs[i]?).any (·.1 == chg) && hk[i]? == hk[outs.length]?
    (List.range outs.length).filter fun i =>
      !(P.own && cap + (outs.map (·.2.1)).sum ≤ P.MAX.toNat && same i && !(ins.isEmpty && (List.range outs.length).all same))
  | _ => []
variable (x : List Ev)
/-- plan r: number of inputs, outputs kept -/
def lay (r : Nat) : Nat × List Nat :=
  (x.findSome? fun e => match e with | .plan r' _ _ ins .. => if r == r' then some (ins.length, kept P e) else none | _ => none).getD (0, [])
/-- new number of output i; out of range if folded -/
def rn (r i : Nat) : Nat := (lay P x r).2.idxOf i
def ren : NRef → NRef | .out r i => .out r (rn P x r i) | n => n
def renI (n : INote) : INote := { n with ref := n.ref.map (ren P x), clsRef := n.clsRef.map (ren P x) }
def slot (k : Nat) (kp : List Nat) (i : Nat) : Option Nat := if i < k then some i else if i - k ∈ kp then some (k + kp.idxOf (i - k)) else none
def foldE (e : Ev) : Ev := match e with
  | .plan r p tip ins outs pub cap chg m len ext hk tape ok => let os := (kept P e).filterMap (outs[·]?)
    .plan r p tip (ins.map fun y => (y.1, ren P x y.2)) os pub (cap + (outs.map (·.2.1)).sum - (os.map (·.2.1)).sum) chg m len ext
      ((kept P e ++ [outs.length]).filterMap (hk[·]?)) tape ok
  | .join r h k ord ok => .join r h k (ord.filterMap (slot (lay P x r).1 (lay P x r).2)) ok
  | .ask s a tip n pol l ok => .ask s a tip (ren P x n) pol l ok
  | .block b par ep vs fs hon ok =>
    .block b par ep vs (fs.map fun f => { f with ins := f.ins.map (renI P x), outs := f.outs.map (renI P x), chg := f.chg.map (renI P x) }) hon ok
  | .deliver a n tip => .deliver a (renI P x n) tip
  | .credit a n tip ok => .credit a (ren P x n) tip ok
  | .reveal (.note n) => .reveal (.note (ren P x n))
  | e => e
def foldX : List Ev := if P.own then x.map (foldE P x) else x
/-- the shape, read on X* -/
def shapeX : Leak := fun C x => shape C (foldX P x)
end LedgerRules.Own
