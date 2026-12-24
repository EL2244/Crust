import Refine.MoulinMajorityFull.RelayCost.Proof.Calls
import Refine.MoulinMajorityFull.RelayCost.Proof.Tests
/-! # The cost of the relay: the theorems -/
namespace Refine.MoulinMajorityFull
theorem relay_cost : RelayCost := Cost.relay_cost
theorem tests_decided : TestsDecided := Plain.tests_decided
theorem procedures_run : Plain.Runs := Plain.runs
end Refine.MoulinMajorityFull
