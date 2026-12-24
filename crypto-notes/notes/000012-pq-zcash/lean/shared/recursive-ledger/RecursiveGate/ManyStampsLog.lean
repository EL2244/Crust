import RecursiveGate.ClosedInstanceTest
/-! The closed instance for many stamps on one log: the test of the objects, and of each statement. -/
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows
variable (R : Rg) (g : Gt) (n : ℕ) (F : ℕ → Fil) (E : Array Cx) (find : UInt64 → ℕ) (ix : K → ℕ) (r : Rgy)
def foR : Bool := (find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) &&
  instOk (xof cF) cF (fun u => inE E find (ofCu u)) R g.V g.X tv g.cap (fun i v => if g.wd i then LedgerRules.BackendDecider.CarryBlocks.rdW (g.xb i) (g.ct i) v else v) g.a n (obF F) ix (fun j => (walkX E find (uD R.key) (F j).st).1.l) &&
  (range n).all (honI R g F E find r)
def forest : Bool := let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); foR (Rg.of g.key g.k g.S g.kids (memo t shOf)) g n F E find ix r
/-- object j answers the statement (a, ws) -/
def rootAt (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (one many : ℕ) (blk : Bool) (a : LedgerRules.ChainCircuits.W4) (ws : List (List LedgerRules.ChainCircuits.W4)) (j : ℕ) : Bool :=
  j < n ∧ idH r one many blk ws = (F j).id ∧ r.rk + 1 + blk.toNat = (F j).rank ∧ r.ka = g.X.ka ∧ RootCheck.head (F j).e o r one many blk a ws = (obF F j).m g.R
end RecursiveGate
