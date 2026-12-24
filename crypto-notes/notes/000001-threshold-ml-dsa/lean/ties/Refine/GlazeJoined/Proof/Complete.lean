import Refine.GlazeJoined.Proof.Whole.Key
/-! # The verifiers accept what the provers give -/
namespace Refine.GlazeJoined

theorem completes : Completes := Whole.completes'
theorem keyCompletes : KeyCompletes := Whole.keyCompletes'

end Refine.GlazeJoined
