import LedgerRules.BranchRow
/-! The row's gate on closing strings. q = (statement, blob). -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Codec
/-- bytes 1..32 of the blob are the last word of the table -/
def saltB (q : StmTop W4 × LedgerRules.Bytes) : Bool := (openTop q.2).any fun b => q.1.table.getLast?.any fun a => b.take 32 == w4.enc a
/-- one stamp: the salt, then cap, table, apart, and the proof -/
def gateTop (cap : Nat) (salt : Bool) (top : List W4 → List W4 → LedgerRules.Bytes → Bool) (q : StmTop W4 × LedgerRules.Bytes) : Bool := (!salt || saltB q) && closedTop cap top q
def blkCap {α} (nst : Nat) (l : List α) : Bool := l.length ≤ nst
/-- one block -/
def rowOk (cap nst : Nat) (salt : Bool) (top : List W4 → List W4 → LedgerRules.Bytes → Bool) (l : List (StmTop W4 × LedgerRules.Bytes)) : Bool := blkCap nst l && l.all (gateTop cap salt top)
/-- start test: la = head word 14 of the image; tables have at most 2 E entries (headTop and headQ test the same) -/
def laOk (lgE la : Nat) : Bool := lgE < la
theorem gateTop_le {cap salt top q} (h : gateTop cap salt top q = true) : closedTop cap top q = true := (Bool.and_eq_true_iff.1 h).2
end CompiledCircuits
