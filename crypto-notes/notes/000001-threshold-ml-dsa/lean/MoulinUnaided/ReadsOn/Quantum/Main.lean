import MoulinUnaided.ReadsOn.Quantum.Proof
import MoulinUnaided.JoinedQuantumWire.Deep.Main
import MoulinUnaided.Refused.QuantumWire.Main
import Common.Channels.Quantum.Solvers.Main
namespace MoulinUnaided.Joined.QuantumWire.ReadsOn.Main
theorem step : Step := step_of Common.Channels.Quantum.Solvers.Main.played MoulinUnaided.Refused.QuantumWire.joined_played
theorem quantum : Secure := secure_of step MoulinUnaided.Joined.QuantumWire.Deep.Main.secure
end MoulinUnaided.Joined.QuantumWire.ReadsOn.Main
