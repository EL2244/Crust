import Refine.GyreHelpedBatch.Proof.Prepare
import Refine.GyreHelpedBatch.Main.Outputs
import Refine.GyreHelpedBatch.Main.Pack
/-! # Top theorems on the preparer -/
namespace Refine.GyreHelpedBatch

theorem ownKey : OwnKey := Preparing.ownKey_of guards
theorem asCaller : AsCaller := Preparing.asCaller
theorem inGames : InGames := Preparing.inGames_of guards
theorem prepared : Prepared := Preparing.prepared_of packs prepares follows guards
end Refine.GyreHelpedBatch
