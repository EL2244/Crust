import Aggregate.Kernel.Proof.RowsDefs
/-! # Faults that the tests on rows must refuse

A generated module runs single pieces on data with one fault, and shows that the flag is set. -/

namespace Aggregate.Iop.Fidelity.Kernel

def Plc.put (p : Plc) (i v : Nat) : Plc :=
  { p with segs := .n i p.segs (.n (i + 1)
      (.s i 1 0 0 (v + (p.mask + 1) - Nat.land (tabAt p.tab 0) p.mask)) p.segs) }

def TT.more (k : Nat) : TT → TT
  | .e => .e
  | .n w a b => .n (w % 65536 + 1 + 65536 * (k + 2 ^ 112 * (w / 65536))) a b

variable (D : Dat)

def termAt (j x : Nat) (c : Option Nat) : Nat :=
  let R := x / 32
  match (cand D D.deep (R / 8)).1.find? fun t => f16 (tplAt D t.tpl) (16 * (64 * j + x % 32)) != 0 &&
      t.r0 ≤ R && t.sr != 0 && (R - t.r0) % t.sr == 0 && (R - t.r0) / t.sr < t.len ||
      f16 (tplAt D t.tpl) (16 * (64 * j + x % 32)) != 0 && t.r0 == R with
  | some t => t.tpl + 2 ^ 16 * R + 2 ^ 48 * (t.c0 + t.sc * ((R - t.r0) / t.sr)) + 2 ^ 80 + 2 ^ 96 * c.getD t.coef
  | none => 0

def rowMoved (n : Nat) : Dat := { D with row := D.row.put n (D.row.at n ^^^ 1) }
def groupMoved (n : Nat) : Dat := { D with group := D.group.put n (D.group.at n ^^^ 1) }
def linMoved (n : Nat) : Dat := { D with lin := D.lin.put n (D.lin.at n ^^^ 1) }
def wireMoved (n : Nat) : Dat := { D with wire := D.wire.put n (D.wire.at n ^^^ 1) }
def callOutside (n : Nat) : Dat := { D with unit := D.unit.put n D.unit.mask }
def andMoved (n : Nat) : Dat := { D with and := D.and.put n 0 }
def pairDropped (n : Nat) : Dat := { D with terms := D.terms.more (termAt D 3 (D.lin.at n) none) }
def coefChanged (n : Nat) : Dat := { D with terms := D.terms.more (termAt D 0 (D.row.at n) (some 2)) }
def rewritten (n : Nat) : Dat := { D with row := D.row.put n (D.row.at n) }

end Aggregate.Iop.Fidelity.Kernel
