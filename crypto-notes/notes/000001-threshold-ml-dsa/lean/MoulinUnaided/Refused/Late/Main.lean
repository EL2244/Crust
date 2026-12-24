import MoulinUnaided.Refused.Late.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.Late
theorem released_online : Released.Refused.Online := Released.Main.onlineBorn
theorem released_secure : Released.Refused.Secure := Released.Main.secureBorn
theorem released_quantum : Released.Quantum.Refused.Secure := Released.Main.secure_quantumBorn
theorem released_quantum_stock : Released.Quantum.Refused.AtStock := Released.Main.secure_quantum_stockBorn
theorem released_quantum_figure : Released.Quantum.Refused.Figure := Released.Main.secure_quantum_figureBorn
theorem released_played : Released.Quantum.Refused.Played := Released.Main.playedBorn
theorem strong_online : Strong.Refused.Online := Strong.Main.onlineBorn
theorem strong_secure : Strong.Refused.Secure := Strong.Main.secureBorn
theorem strong_quantum : Strong.Quantum.Refused.Secure := Strong.Main.secure_quantumBorn
theorem strong_quantum_figure : Strong.Quantum.Refused.Figure := Strong.Main.secure_quantum_figureBorn
theorem strong_played : Strong.Quantum.Refused.Played := Strong.Main.playedBorn
theorem lists_secure : Lists.Refused.Secure := Lists.Main.secureBorn
theorem lists_quantum : Lists.Refused.QuantumSecure := Lists.Main.secure_quantumBorn
theorem lists_figure : Lists.Refused.Figure := Lists.Main.figureBorn
theorem lists_played : Lists.Refused.Played := Lists.Main.playedBorn
theorem larger : LateLarger := lateLarger
end MoulinUnaided.Refused.Late
