import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Proof
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Early
/-! # The theorems on early stores in the sealed game on bytes with chosen keys and resharing -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem gate : Gate := gate_holds
theorem gate_quantum : GateQuantum := gateQuantum_holds
theorem gate_by : GateBy := gateBy_holds
theorem Vetted.gate : Vetted.Gate := vettedGate
theorem Vetted.gate_quantum : Vetted.GateQuantum := vettedGateQuantum
theorem Vetted.gate_by : Vetted.GateBy := vettedGateBy
theorem gate_early : Early := Seen.early
theorem Vetted.share_named : ShareNamed := named_of signs_on_bytes
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
