import MoulinUnaided.Refused.QuantumWire.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.QuantumWire
theorem secure : QuantumWire.Refused.Secure := QuantumWire.Main.secureBorn
theorem at_stock : QuantumWire.Refused.AtStock := QuantumWire.Main.at_stockBorn
theorem in_numbers : QuantumWire.Refused.Figure := QuantumWire.Main.in_numbersBorn
theorem played : QuantumWire.Refused.Played := QuantumWire.Main.playedBorn
theorem joined_secure : Joined.QuantumWire.Refused.Secure := Joined.QuantumWire.Main.secureBorn
theorem joined_at_stock : Joined.QuantumWire.Refused.AtStock := Joined.QuantumWire.Main.at_stockBorn
theorem joined_in_numbers : Joined.QuantumWire.Refused.Figure := Joined.QuantumWire.Main.in_numbersBorn
theorem joined_played : Joined.QuantumWire.Refused.Played := Joined.QuantumWire.Main.playedBorn
end MoulinUnaided.Refused.QuantumWire
