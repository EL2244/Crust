import AuthorizationDebts.GateAlgebraRelations
import LedgerRules.ClosedConfiguration
import RecursiveNode.Keys
import tools.PartFile
/-! The statements that the check looks for in the prototype's circuits, one list of parts an id: with debts, or with the hidden signer alone. The other ids keep the recursive design's parts. -/
namespace Tools
open CompiledCircuits CompiledCircuits.FrameRows LedgerRules.ChainCircuits LedgerRules.RecursiveRows List
/-- the test network, with the 17 kB signer -/
def cfg : CompiledCircuits.Cfg := { net := 1, C := 4, lgE := 12, L := 0, lag := 511, dI := 25, room := 65536, dH := 32, maxN := 4095, pid := 0, branch := 1, one := 1, D := 0, pend := 0, own := 0, win := 2, age := 0, dv := 3, two := 0, K := 16384, dQuad := 13, m := 8, ts := 1, r := 16, d := 4, sc := 2 }
/-- groups in rl; machine and walk steps in rj, walk steps in jn; the identifier of the lattice signer's parameters -/
structure Sizes where
  (groups mach walk walkJ : Nat)
  pid : W4
def sizes : Rd Sizes := do
  let u := do pure (UInt64.ofNat (← word))
  pure ⟨← word, ← word, ← word, ← word, ← u, ← u, ← u, ← u⟩
def readWith {α} (f : Rd α) (p : String) : IO α := do pure ((f.run (← IO.FS.readBinFile p)).run 0).1
/-- null sgx rl; lj lk; rj ra for 2 rows (13, 15) and for 4 rows (22, 21); jn; wq and its row leaf of 32 rows -/
def ids (debts : Bool) : List Nat := [8, 9, 11] ++ if debts then [12, 14, 13, 15, 22, 21, 20, 23, 24] else []
def rows (i : Nat) : Nat := if i = 15 then 2 else if i = 21 then 4 else if i = 24 then 32 else 0
variable (z : Sizes)
def os (i : Nat) : List Nat := if i = 8 then [8, 12 + cfg.d] else if i = 9 ∨ i = 11 then [8] else []
def nulR : Rel Ck := RecursiveSoundness.gR cfg.d 1 false (os 8)
/-- the relation of a step -/
def appR (debts : Bool) (i : Nat) : Rel Ck :=
  if i = 8 then nulR else if i = 9 then (if debts then WideDebts.sgR cfg.d 1 else RecursiveSoundness.gR cfg.d 1 true [8])
  else if i = 11 then (if debts then WideDebts.rlR cfg.P cfg.d 1 false z.groups else RecursiveSoundness.rlR cfg.P cfg.d 1 z.groups)
  else if i = 12 then WideDebts.ljR cfg.d 1 1 else if i = 23 then wrapR else if i = 20 then WideDebts.rjR true z.mach z.walkJ else WideDebts.rjR false z.mach z.walk
/-- for controls: the relation without the check numbered k in `StepsAndDeletableChecks` (none if k = 0) -/
def without (k : Nat) (R : Rel Ck) : Rel Ck := { R with cks := fun A v => (R.cks A v).filter fun c => k = 0 ∨ c.1 ≠ .slot (143 + k) }
/-- chaining values for the key word and for the digest of a one-time key -/
def tie (row : Bool) : Stm := tieZ (cfg.cv 196) (cvK cfg.nt z.pid 198) row
def sigs (i : Nat) : List Part := (range (os i).length).flatMap fun n => let q := names (1200 + 8 * n) 8
  [rel s!"row{n}" ((rowR.moved free false).stm cfg.cv) (names (1100 + 4 * n) 4 ++ q), rel s!"sig{n}" cfg.G q]
/-- In a leaf the first names are the columns of the region: t1 and h in lk; t1, kd, the number and f for each row of ra. -/
def parts (debts : Bool) (i : Nat) (cut := 0) : List Part := let p := names 50000
  if i = 14 then [rel "frame" (lkS 14 kA (cfg.cv 1054)) (p 8), rel "tie" (tie z false) (p 8 ++ names 0 704)]
  else if rows i ≠ 0 then rel "frame" (plS (.ofNat 64 i) kA) (p 4) :: rel "list" ((raR (rows i)).stm cfg.cv) (p (4 + 8 * (rows i))) :: (range (rows i)).map fun n => rel s!"tie{n}" (tie z true) (names (50004 + 8 * n) 8 ++ names (329 * n) 329)
  else rel "app" ((without cut (appR z debts i)).stm cfg.cv) ((if i = 8 then names 0 4 else names 0 8) ++ (if i = 12 ∨ i = 13 ∨ i = 22 then names 14 4 else []) ++ names 1100 (4 * (os i).length)) :: sigs i
end Tools
