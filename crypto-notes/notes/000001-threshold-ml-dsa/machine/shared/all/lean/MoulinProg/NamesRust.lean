import MoulinProg.NamesRustA
import MoulinProg.NamesRustB
import MoulinProg.NamesRustC
import MoulinProg.NamesRustD
/-! Names and numbers match in the Rust text of the printed program. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf Threshold.Lang.Rust
theorem rust_uniq : C.uniq 65521 ((globalsK linkL JCode.shipped tableL).map key) = true := by decide +kernel
theorem shipped_names_rust {P : Program} (h : Program.check JCode.shipped = .ok P) : NamesMatch P :=
  names_ok h calls_in tables_in (all_parts good0 good1 good2 good3) (C.uniq_ok rust_uniq) (by decide +kernel)
end Threshold.MoulinProg
