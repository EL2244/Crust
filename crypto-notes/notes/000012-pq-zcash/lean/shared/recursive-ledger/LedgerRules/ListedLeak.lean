import LedgerRules.CoreLeak
/-! The leak of the recursive design with lists: the design's leak with the row of lists of L0, and the class. -/
namespace LedgerRules.Lists
open LedgerRules.AllowedLeakage
variable (g : CoreLeakView.Dial) (ep : Pol → List Nat) (C : List Role)
/-- an answered ask that C is shown -/
def shownA : Ev → Option (Acct × NRef × Pol) | .ask _ a _ i pol to true => if to.any C.contains then some (a, i, pol) else none | _ => none
/-- of a list: its range, whether the birth row is read, whether the note's list is sent, the number of decoy lists -/
def kyP (pol : Pol) : Nat × Nat × Nat := if pol.mode = 0 then (pol.lo, pol.hi, 1 + 2 * pol.birth.toNat + 4 * pol.real.toNat + 8 * pol.decoys) else (0, 0, 0)
/-- L0's row: the nullifiers of the note at the epochs ep, by name -/
def row (s : CoreLeakView.S) (e : Ev) : LEv := match shownA C e with
  | some (_, i, pol) => .both (.list [.chain] (kyP pol).2.1 (kyP pol).1 (if pol.mode = 0 ∧ pol.real then [([], (ep pol).map (·, .nf (CoreLeakView.ref s i).1))] else [])) (.own (kyP pol).2.2)
  | none => .hid
/-- the recursive design's ledger with one more row an event -/
def plus (s : CoreLeakView.S) (x : List Ev) : CoreLeakView.S := { s with t.out := (x.map (row ep C s)).reverse ++ s.t.out, ex := .replicate x.length .nil ++ s.ex }
/-- CoreLeakView.leakNm on it: one renaming for chain, pool and lists -/
def leakL : Leak := fun C x => let s := plus ep C (CoreLeakView.run g x) x; let C := .chain :: C; let d := leakN (CoreLeakView.on g) C (CoreLeakView.lower g s C)
  number (.cons d (CoreLeakView.extras g s C d.words))
/-- lists that C is shown have fresh decoys or none (the rest holds of every credited note; it is tested, not proved) -/
def listed (x : List Ev) : Bool := x.all fun e => (shownA C e).all fun (a, i, pol) => pol.mode != 0 ||
  (pol.decoys == 0 || !pol.det) && pol.hi < 2 ^ 64 && (CoreLeakView.ref (CoreLeakView.run g x) i).2 && (CoreLeakView.ref (CoreLeakView.run g x) i).1.key == some a
end LedgerRules.Lists
