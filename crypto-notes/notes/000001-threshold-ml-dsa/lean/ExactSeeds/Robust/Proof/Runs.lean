import ExactSeeds.Robust.Proof.RunsCarry
import ExactSeeds.Robust.Proof.RunsAudit
import ExactSeeds.Robust.Proof.RunsSound
/-! # Honest runs of the robust form sign -/
namespace ExactSeeds.Robust.Proof
open Robust.Completes

theorem signs : Signs := signs_of ExactSeeds.Proof.marks
theorem stockLoop : StockLoop := stockLoop_of signs
theorem carried : Robust.Completes.Carried := carried_of ExactSeeds.Proof.marks
theorem accepted : Accepted := accepted_of signs carried
theorem canSign : CanSign := canSign_of signs
end ExactSeeds.Robust.Proof
