import Block.Refused.Proof
/-! # The top theorems on blocks in the model that bears all corrupt parties -/
namespace Block.Refused
theorem online : Online := Proof.online
theorem secure : Lines := Proof.lines
theorem secure_quantum : QuantumLines := Proof.quantumLines
theorem played : Played := Proof.played
end Block.Refused
