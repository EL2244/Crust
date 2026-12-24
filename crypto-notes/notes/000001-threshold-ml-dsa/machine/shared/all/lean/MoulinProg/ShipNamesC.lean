import MoulinProg.ShipNamesB
/-! The names in the C text of the printed program. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf
theorem cGood2 : (part 4 allL 2).all (C.good cKeys) = true := by decide +kernel
theorem cGood3 : (part 4 allL 3).all (C.good cKeys) = true := by decide +kernel
theorem cUniq : C.uniq 65521 cKeys = true := by decide +kernel
theorem c_names {P : Program} (h : Program.check JCode.shipped = .ok P) : C.Names P :=
  C.names_ok h calls_in tables_in globals_nodup cUniq (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (all_parts cGood0 cGood1 cGood2 cGood3)
end Threshold.MoulinProg
