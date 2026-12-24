import Refine.GyreHelpedBatch.Proof.KeygenTop
import Refine.GyreHelpedBatch.Proof.Receives
/-! # Top theorems on a party of key generation -/
namespace Refine.GyreHelpedBatch
theorem generates : Generates := generates'
theorem takesOnce : TakesOnce := takes_once
theorem lends : Lends := lends_done
theorem receives : Receives := receives'
theorem namesParties : NamesParties := namesParties'
theorem images : Images := images'
end Refine.GyreHelpedBatch
