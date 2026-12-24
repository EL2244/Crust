import MoulinUnaided.Adaptive.Refused.Proof
import Moulin.IdealSigner.Main
/-! # The top theorems under adaptive corruption, where only a move that starts can lose the key -/
namespace MoulinUnaided.Adaptive.Refused
theorem signing : Signing := Proof.signing
theorem secure : Secure := Proof.secure Moulin.IdealSigner.secure_classical
theorem gains : Gains := Proof.gains
end MoulinUnaided.Adaptive.Refused
