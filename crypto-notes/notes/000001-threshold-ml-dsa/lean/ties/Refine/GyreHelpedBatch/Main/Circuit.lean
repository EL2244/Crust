import Refine.GyreHelpedBatch.Proof.Circuit.Chain
import Refine.GyreHelpedBatch.Main.Pack
/-! # The circuit of the crate gyre-helped -/
namespace Refine.GyreHelpedBatch

theorem prepares : Prepares := Attempt.prepares_of fun w => (packs w).2.2
end Refine.GyreHelpedBatch
