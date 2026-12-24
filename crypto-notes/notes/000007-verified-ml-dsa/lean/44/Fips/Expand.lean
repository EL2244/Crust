import Game.Oracles
import Fips.Set
/-! The samplers of FIPS 204 that the verifier runs, for ML-DSA-44, on a bounded part of their streams
(FIPS 204, Appendix C, asks for at least 894 and 221 bytes). -/
namespace MlDsa.Fips

export OnLists (coeffs)
def rejNTTPoly : Bytes → Orc (List Nat) := OnLists.rejNTTPoly (hash .shake128)
def expandA : Bytes → Orc (List (List Nat)) := OnLists.expandA (hash .shake128)
def sampleInBall : Bytes → Orc ((Nat → Int) × Nat) := OnLists.sampleInBall (hash .shake256) 256
end MlDsa.Fips
