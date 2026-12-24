import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.Proof
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.Early
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.EarlyMove
/-! # The theorems on early stores in the sealed game of helped Moulin on bytes with chosen keys and resharing -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem gate : Gate := gate_holds
theorem gate_quantum : GateQuantum := gateQuantum_holds
theorem gate_by : GateBy := gateBy_holds
theorem Vetted.gate : Vetted.Gate := vettedGate
theorem Vetted.gate_quantum : Vetted.GateQuantum := vettedGateQuantum
theorem Vetted.gate_by : Vetted.GateBy := vettedGateBy
theorem gate_early : Early := Seen.early
theorem gate_early_in_move : EarlyInMove := Seen.After.Idle.earlyInMove
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
