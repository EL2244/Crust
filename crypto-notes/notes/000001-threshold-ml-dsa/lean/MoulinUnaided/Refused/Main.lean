import MoulinUnaided.Refused.Proof
import Moulin.IdealSigner.Main
/-! # The top theorems on unaided Moulin in the model that bears all corrupt parties -/
namespace MoulinUnaided.Refused
theorem online : Online := Proof.online
theorem secure : Secure := Proof.secure Moulin.IdealSigner.secure_classical
theorem secure_quantum : QuantumSecure := Proof.quantumSecure Moulin.IdealSigner.secure_quantum
theorem played : Played := Proof.played
end MoulinUnaided.Refused
