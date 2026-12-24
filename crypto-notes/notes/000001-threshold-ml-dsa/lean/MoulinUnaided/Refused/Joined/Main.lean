import MoulinUnaided.Refused.Joined.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.Joined
theorem secure : Joined.Refused.Secure := joined_secureBorn
theorem wire_secure : Joined.Refused.WireSecure := joined_wire_secureBorn
theorem keyed_secure : Joined.Refused.KeyedSecure := joined_keyed_secureBorn
theorem quantum : Joined.Quantum.Refused.Secure := joined_quantumBorn
theorem stock : Joined.Quantum.Refused.AtStock := joined_stockBorn
theorem figure : Joined.Quantum.Refused.Figure := joined_figureBorn
theorem played : Joined.Quantum.Refused.Played := joined_bornBorn
theorem many_secure : Joined.Many.Refused.Secure := many_secureBorn
theorem many_quantum : Joined.Many.Refused.QuantumSecure := many_quantumBorn
theorem larger : JoinedLarger := joinedLarger
end MoulinUnaided.Refused.Joined
