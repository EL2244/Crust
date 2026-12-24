import CoordinatorProg.ShipA
/-! The procedures of the printed coordinator, each on its own text, and the names in the C text. -/
namespace Threshold.CoordinatorProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode
def cKeys : List Nat := C.outerKeys tableL linkL shippedR
theorem cGood : allL.all (C.good cKeys) = true := by decide +kernel
theorem fine : linkL.all (·.fine) = true := by decide +kernel
theorem cUniq : C.uniq 65521 cKeys = true := by decide +kernel
theorem c_names {P : Program} (h : Program.check shippedR = .ok P) : C.Names P :=
  C.names_ok h calls_in tables_in globals_nodup cUniq (by decide +kernel) (by decide +kernel) (by decide +kernel) (List.all_eq_true.1 cGood)
end Threshold.CoordinatorProg
