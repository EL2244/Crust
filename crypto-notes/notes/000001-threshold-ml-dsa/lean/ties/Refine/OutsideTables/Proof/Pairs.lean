import Refine.OutsideTables.Proof.Pairs.Finish
import Refine.OutsideTables.Proof.Pairs.Relay
import Refine.OutsideTables.Proof.Pairs.Honest
/-! # Pair keys -/
namespace Refine.OutsideTables.Proof
open Pairs

theorem stored_holds : Stored := Pairs.stored_holds
theorem paired_holds : Paired := fun W _ _ K => ⟨new_spec K W, fun _ _ b H => ⟨step_spec K W H b, finish_spec W H b⟩, fun _ round m h => relay_spec W h round m⟩
theorem agreed_holds : Agreed := Pairs.agreed_holds

end Refine.OutsideTables.Proof
