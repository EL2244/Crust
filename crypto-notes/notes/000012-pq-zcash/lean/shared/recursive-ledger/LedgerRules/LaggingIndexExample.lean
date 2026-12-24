import LedgerRules.LiveFairRuns
/-! The non-vacuity run of the liveness theorems under the one-word window with a lagging index. -/
namespace LedgerRules.Safe.Demo
set_option maxRecDepth 100000
set_option Elab.async false
def lW : BT Nat := eval% BT.of kG (allL PW false 5 12)
theorem w0 : okStart PW false 5 12 lW = true := by decide +kernel
theorem w1 : okAt PW false 5 12 lW 0 7 = true := by decide +kernel
theorem w2 : okAt PW false 5 12 lW (0 + 7) 3 = true := by decide +kernel
theorem w3 : okAt PW false 5 12 lW (0 + (7 + 3)) 2 = true := by decide +kernel
theorem w4 : okAt PW false 5 12 lW (0 + (7 + 3 + 2)) 3 = true := by decide +kernel
theorem live_oneWord : Lived PW false 5 12 := lived w0
  (okAt_add (k := 7 + 3 + 2) (l := 3) (okAt_add (okAt_add w1 w2) w3) w4)
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.live_oneWord
