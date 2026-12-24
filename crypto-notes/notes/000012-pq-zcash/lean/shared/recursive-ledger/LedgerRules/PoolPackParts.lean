import LedgerRules.CoreLeak
/-! What a pool pack shows under the tower profile beside the recursive design's leak: its parts. A part is named by the first send that showed its proof alone. -/
namespace LedgerRules.Pool
open LedgerRules.AllowedLeakage
def seenE (C : List Role) : Ev → Bool | .send _ l => l.any C.contains | _ => false
def sendE (C : List Role) (u : Nat) : Ev → Bool | .send v l => v == u && l.any C.contains | _ => false
/-- the wallet proofs that pack v carries (newest event first); keep v u: a form of u's plan is still in v -/
def lvs (keep : Nat → Nat → Bool) : List Ev → Nat → List Nat
  | [], _ => []
  | .prove u _ _ _ _ _ _ ok :: r, v => if v = u then (if ok then [u] else []) else lvs keep r v
  | .agg u _ _ op a ok :: r, v => if v = u then (if ok then ((if op = .merge then a else a.take 1).flatMap (lvs keep r)).filter (keep u) else []) else lvs keep r v
  | _ :: r, v => lvs keep r v
def keepK (s : CoreLeakView.S) (v u : Nat) : Bool := (CoreLeakView.ents s v).any fun y => (CoreLeakView.ents s u).any (·.1.p.me == y.1.p.me)
def leaves (g : CoreLeakView.Dial) (x : List Ev) : Nat → List Nat := lvs (keepK (CoreLeakView.run g x)) x.reverse
def first (C : List Role) (x : List Ev) (u : Nat) : Nat := x.findIdx (sendE C u)
/-- one row a seen send: the set of its parts, each by the place of its first send. No name, so one isomorphism reads both halves. -/
def rowE (g : CoreLeakView.Dial) (C : List Role) (x : List Ev) : Ev → Option (List Nat)
  | .send v l => if l.any C.contains then some (((leaves g x v).map (first C x)).mergeSort) else none | _ => none
def rowD : Option (List Nat) → Doc Nat | none => .nil | some l => .cons (.n 1) (.list (l.map fun k : Nat => .n k))
def leakP (g : CoreLeakView.Dial) : Leak := fun C x => .cons (leakK g C x) (.list (x.map fun e => rowD (rowE g C x e)))
/-- every part of a shown pack is shown alone too, at some time -/
def rooted (g : CoreLeakView.Dial) (C : List Role) (x : List Ev) : Bool := x.all fun
  | .send v l => !l.any C.contains || (leaves g x v).all fun u => x.any (sendE C u) | _ => true
end LedgerRules.Pool
