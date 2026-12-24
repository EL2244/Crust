import MoulinUnaided.Refused.Forms.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.Forms
theorem secure_on_wire : WireSecure := secure_on_wireBorn
theorem secure_on_keys : Exchanges.Refused.Secure := secure_on_keysBorn
theorem secure_sampled : SampledSecure := secure_sampledBorn
theorem secure_many : ManySecure := secure_manyBorn
theorem secure_quantum_stock : Quantum.Refused.AtStock := secure_quantum_stockBorn
theorem secure_quantum_figure : Quantum.Refused.Figure := secure_quantum_figureBorn
theorem secure_quantum_many : Quantum.Refused.ManySecure := secure_quantum_manyBorn
theorem played : Quantum.Refused.Played := Quantum.Main.playedBorn
theorem played_many : Quantum.Refused.ManyPlayed := Many.Main.playedBorn
theorem larger : FormsLarger := formsLarger
end MoulinUnaided.Refused.Forms
