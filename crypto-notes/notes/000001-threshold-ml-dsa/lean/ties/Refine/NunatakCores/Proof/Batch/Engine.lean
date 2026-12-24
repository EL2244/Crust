import Refine.NunatakCores.Statement.Batch
import Refine.SeedEngine.Proof.Safe
import Refine.SeedEngine.Proof.Relay
import Refine.SeedEngine.Proof.Roots
/-! # The claims on the engine that batches use -/
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Result Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof

theorem joins : Joins := joins_holds
theorem takes : TakesReplies := takesReplies_holds
theorem finishes : Batch.Finishes := finishes_holds
theorem sends : SendsMessages := sendsMessages_holds
theorem gifts : TakesGifts := takesGifts_holds
theorem tells : Tells := tells_holds
theorem relays : Batch.Relays := relays_holds
theorem roots : Roots := Refine.SeedEngine.Proof.roots_holds

end Refine.NunatakCores.Prep
