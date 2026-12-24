import Graupel.Keygen.Quantum.Proof.Tosses.Top
import Graupel.Keygen.Quantum.Proof.Tosses.Hide
import Graupel.Keygen.Quantum.Proof.Tosses.Bind
import Graupel.Keygen.Quantum.Proof.Tosses.Defer
import Graupel.Keygen.Quantum.Proof.Tosses.Split
import Graupel.Keygen.Quantum.Proof.Tosses.Set
import Graupel.Keygen.Quantum.Proof.Tosses.Settle
/-! # The claim on tosses -/
namespace MoulinUnaided.EngineWire.Tosses.Lifted
theorem claim (h : Graupel.Keygen.Quantum.Opens) : Claim := claim_of (hides h) binds defers splits sets settles
end MoulinUnaided.EngineWire.Tosses.Lifted
