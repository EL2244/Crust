import MoulinUnaided.Witness.Tested
import MoulinUnaided.Proof.Middle
/-! # What a path with the nonce 0 asks of the table and the key -/
noncomputable section
namespace MoulinUnaided.Keyed
open Common Moulin Middle
open IdealSigner (Oracle)

/-- The signature of the pick `p` on the nonce 0. -/
def sig (A : Mat) (s : Pair) (p : Pick) : Sig := let z := offsetVec p.offset + scale p.c (modq s.1)
  ⟨p.ct, z, hintsFor ⟨0, A, high (image A s)⟩ p.c z (bucket (offsetBy A 0 p.offset))⟩
/-- The table gives one matrix, the key is short and kept under each mask of its quotient, the pick at the commitment 0 is `p`, the test
accepts at the noise `2^41`, and the signature verifies. -/
structure Fine (g : Table) (A : Mat) (s : Pair) (msg : Bytes) (p : Pick) : Prop where
  mat : ∀ rho, g (.expandA rho) = A
  short : size s.1 ≤ 4
  bits : testBits s = (true, true)
  kept : ∀ κ, (∀ c, (maskedImage A s κ c).val < 2 ^ 20 * q) ∧ reduceQ (maskedImage A s κ) = image A s
  pick : ∀ rho, pickAt g (rho, high (image A s)) msg 0 = some p
  gate : Accepts .small ((linearForm p.c (cross .small 0 s) (gram .small s) : ℤ) + 2 ^ 41) 0
  valid : ∀ rho, Hop.eval g (accepts (call <| Oracle.hash ·) 55 ⟨rho, A, high (image A s)⟩ msg (sig A s p))
end MoulinUnaided.Keyed
