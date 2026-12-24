import RecursiveGate.ClosedWideTest
import LedgerRules.HonestLogTest
import ServiceChild.HonestLogTest
/-! One log for the recursive design and both children, the tests: a forest with wide members, its roots, the children's proofs. -/
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.WholeMessageStep RootCheck LedgerRules.RecursiveRows CompiledCircuits
variable (g : Gt) (n : ℕ) (F : ℕ → Fil) (E : Array Cx) (find : UInt64 → ℕ) (ix : K → ℕ)
def forR (R : Rg) : Bool := (find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) && instW R g n F E find ix && (range n).all (honJ R g F E find)
def forW : Bool := let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); forR g n F E find ix (Rg.of g.key g.k g.S g.kids (memo t shOf))
/-- object j, narrow, answers the statement (a, ws) -/
def rootW (r : Rgy) (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (one many : ℕ) (blk : Bool) (a : LedgerRules.ChainCircuits.W4) (ws : List (List LedgerRules.ChainCircuits.W4)) (j : ℕ) : Bool :=
  j < n ∧ g.wd (F j).id = false ∧ idH r one many blk ws = (F j).id ∧ r.rk + 1 + blk.toNat = (F j).rank ∧ r.ka = g.X.ka ∧ RootCheck.head (F j).e o r one many blk a ws = (obW g.R F j).m g.R
/-- the texts of both children, and all their runs in the log -/
def kidsB (pk : LedgerRules.ChainCircuits.W4) (P : List HistoryLog.Pf) (Q : List ServiceLog.Pf) : Bool := (HiddenChild.okAll (HiddenChild.chid pk) && CompiledPolyTest.omOk (HiddenChild.SP pk) && HistoryLog.allB E find pk P) && (ServiceTables.okAll (ServiceTables.chid pk) && ServicePolyTest.omOk (ServiceTables.SP pk) && ServiceLog.allB E find pk Q)
end RecursiveGate
