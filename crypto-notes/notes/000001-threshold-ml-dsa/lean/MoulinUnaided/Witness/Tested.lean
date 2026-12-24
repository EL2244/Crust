import MoulinUnaided.Statement.Scheme
/-! # A signature that the verifier can tell from near misses

On a path with the key 0, the matrix 0 and a constant hash, each short response verifies. The test below holds only where this is not
so. It reads one fixed table `g` of the oracles, since it speaks of all messages and all hints. -/
noncomputable section
namespace MoulinUnaided.Witness
open Common Moulin Finset
open IdealSigner (Oracle)
variable (g : (z : Oracle) → z.Answer) (key : Key)

/-- The response `z` is short, and Verify refuses it on the message `m` under each vector of hints. -/
def Refused (m ct : Bytes) (z : Vec 5 Fq) : Prop := size (centred z) < 524288 - 196 ∧
  ∀ h, fixed g (verify (call <| Oracle.hash ·) ⟨key.1, g (.expandA key.1), key.2⟩ m ⟨ct, z, h⟩) = .pure False
/-- The key is that of `s`, its `t₁` is not 0, and the challenge has 49 coefficients other than 0. The response is the sum of the parts
`ys` of the nonce, the offset and `c s₁`. Verify refuses the signature on each other message, and it refuses the response less any one
or more of its terms. -/
def Tested (msg : Bytes) (σ : Sig) (s : Pair) (ys : List (Vec 5 Fq)) : Prop :=
  let c := sampleInBall (g (.hash σ.ct))
  key.2 = high (image (g (.expandA key.1)) s) ∧ key.2 ≠ 0 ∧ #{k | c k ≠ 0} = 49 ∧ (∀ m ≠ msg, Refused g key m σ.ct σ.z) ∧
    ∃ k, let terms := ys ++ [offsetVec k, scale c (modq s.1)]
      σ.z = terms.sum ∧ ∀ l ≠ [], l.Sublist terms → Refused g key msg σ.ct (σ.z - l.sum)
end MoulinUnaided.Witness
