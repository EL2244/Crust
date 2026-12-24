import Refine.GlazeJoined.Proof.Sign
import Refine.GlazeJoined.Proof.Rules.Gates
import Refine.GlazeJoined.Proof.Rules.Adds
/-! # Rules over histories -/
namespace Refine.GlazeJoined

theorem spent : Spent := Rules.spent_of signs
theorem gates' : Gates := Rules.gates_of signs
theorem adds : Adds := Masks.adds

end Refine.GlazeJoined
