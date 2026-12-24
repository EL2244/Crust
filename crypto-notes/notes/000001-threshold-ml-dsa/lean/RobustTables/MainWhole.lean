import RobustTables.MainChain
import RobustTables.Proof.Whole

/-! # Robust Frazil with batches, the run for u, accounts, signatures and pair keys on messages: the theorems -/
namespace RobustTables.MainWhole
open Whole

theorem described : Described := Whole.described
theorem wholeStep : WholeStep := Whole.wholeStep
theorem onWhole : OnWhole := onWhole_of wholeStep MainChain.onChain

end RobustTables.MainWhole
