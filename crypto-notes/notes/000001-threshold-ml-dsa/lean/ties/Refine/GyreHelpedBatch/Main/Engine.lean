import Refine.GyreHelpedBatch.Proof.EngineTop
import Refine.GyreHelpedBatch.Main.Pack
import Refine.GyreHelpedBatch.Main.Deal
import Refine.GyreHelpedBatch.Main.Check
import Refine.GyreHelpedBatch.Proof.Guards
/-! # Top theorems on a helper in a batch -/
namespace Refine.GyreHelpedBatch

theorem follows : Follows := follows_of packs deals checks
theorem shaped : Shaped := shaped_holds
theorem guards : Guards := guards_hold
end Refine.GyreHelpedBatch
