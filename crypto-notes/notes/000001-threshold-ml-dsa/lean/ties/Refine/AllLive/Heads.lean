import Refine.AllLive.Main
import Refine.AllLive.Proof.Link.Game
import Refine.AllLive.Witness.Headed
/-! # The tops on the game with heads -/
namespace AllLive.Tie
theorem unheaded : Unheaded := Heads.unheaded_of wraps
theorem secureHeads : SecureHeads := Heads.secureHeads_of unheaded secure
theorem numbersHeads : NumbersHeads := Heads.numbersHeads_of unheaded askedNumbers
theorem quantumHeads : QuantumHeads := Heads.quantumHeads_of unheaded carried secureQuantum
theorem headBinds : HeadBinds := Heads.headBinds_of wraps
theorem Witness.bothHeads : BothHeads := Witness.bothHeads_of wraps
end AllLive.Tie
