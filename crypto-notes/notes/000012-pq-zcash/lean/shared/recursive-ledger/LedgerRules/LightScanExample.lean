import LedgerRules.LiveFairRuns
import LedgerRules.LiveLight
import LedgerRules.LiveJoin
/-! Non-vacuity of the light Scan, undo and join on the non-vacuity runs of the liveness theorems, with the payment mined and k blocks more. -/
namespace LedgerRules.Safe.Demo.LightScan
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
variable (P : Par) (two : Bool) (R n k : Nat)
abbrev cLt : Core Nat := node P (hGap P two R) true none Nat kG.o
def more : List (Move (cLt P two R)) := wait n ++ .mine (n + 2) [2] :: (range k).map fun i => .mine (n + 3 + i) []
/-- the light verdict at node y, on the advice that the archive of node z gives -/
def light (m : Note Nat) (y z : Node (cLt P two R)) : Bool := let a := arch kG.o P (hGap P two R) z.chain; let ky := kOfA kG.o EK (0, 1)
  (a.find kG.o P z.chain.length (m.cm kG.o)).any fun q => ((hGap P two R).build kG.o a.views (psOne kG.o P (ky.mkk kG.o P m) (birth kG.o P q))).any
    fun rows => acceptL kG.o P (hGap P two R) y.st ky m (((arch kG.o P (hGap P two R) y.chain).find kG.o P y.chain.length (m.cm kG.o)).getD q) rows
def shown' : Bool := (run EK (World.start (cLt P two R)) (more P two R n k)).any fun w => w.nodes.length == n + 4 + k &&
  w.credits.any fun c => w.nodes.zipIdx.all fun (y, t) => let s : St Nat (Win Nat) := y.st; let d := dSt (hGap P two R).doc
    light P two R c.2.1 y y == (0 < t && t ≤ n + 2) && (t ≤ n + 2 || (w.nodes[n + 2]?).all (!light P two R c.2.1 y ·)) &&
    ((w.nodes[t + 1]?).all fun z => d (undo (hGap P two R) z.st (mark P (hGap P two R) s)) == d s) &&
    let j := ((t - 1) / P.E - (1 + two.toNat)) * P.E
    d (rebuild kG.o P t s.ancs s.fr (s.spf.getLast?.join.getD 0) (PrunedWindows.rebuild kG.o P two t j s.hs.cur ((views kG.o P y.chain).drop j)) s.last) == d s
theorem light_twoWord : shown' PI true 6 4 6 = true := by decide +kernel
theorem light_oneWord : shown' PW false 5 5 9 = true := by decide +kernel
end LedgerRules.Safe.Demo.LightScan
#print axioms LedgerRules.Safe.Demo.LightScan.light_twoWord
#print axioms LedgerRules.Safe.Demo.LightScan.light_oneWord
