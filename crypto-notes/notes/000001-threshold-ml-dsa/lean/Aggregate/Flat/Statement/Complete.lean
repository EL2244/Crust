import Aggregate.Flat.Statement

/-! # Valid signatures give a proof that can pass -/

noncomputable section
namespace Aggregate.Flat
open Common Finset Aggregate.Iop Aggregate.Reader
open Aggregate.Iop.Fields (K E2)
open Fips204 (real Bound ml65 verifyInternal)

/-- **The converse of `Meaning`.** A signature that the standard's verifier accepts, with SampleInBall reading 264 bytes
at most, gives a slot that meets the circuit and the ring rows, holds the message representative, is zero after it, and
unpacks to that signature. -/
def Fills : Prop := ∀ y s key mu j (M sig : Bytes) (b : Bound), j < s → b.ball ≤ 264 →
  verifyInternal ml65 real b (key j) M sig = some true →
  (∀ i : Fin 8, mu j i = (wordsOf (real.h (real.h (key j) 64 ++ M) 64)).getD i 0) →
  ∃ z, circuit.check z ∧ (pub y s key mu).Mu j z ∧ (pub y s key mu).Ring j z ∧ (∀ i, 8184 ≤ i → z i = 0) ∧
    signatureOf real (key j) M (.of fun c g => .of fun u => Decode.digit (Decode.blk z) (g + 6 * c) u) = sig

/-- `sig i` is such a signature of each signer `i`. SampleInBall reads more than 264 bytes with chance 2^-444 on uniform bytes
(computed), and
honest signers meet this where `b.ball ≤ 264` (`Fips204.correct`). -/
def Claim.Signs (x : Claim) (sig : ℕ → Bytes) : Prop :=
  ∀ i ∈ x.signers, ∃ b : Bound, b.ball ≤ 264 ∧ verifyInternal ml65 real b (x.key i) (x.message i) (sig i) = some true
/-- Each signer has such a signature. -/
def Claim.Signed (x : Claim) : Prop := ∃ sig, x.Signs sig
/-- **A control on the rounds.** Such claims exist: one signer, with a key and a signature of the standard's test
vector. For each claim of fit size and its signatures, some table is a witness whose slot `j` unpacks to the signature of
signer `j`, its codeword `f` is zero on the columns that are not sent, and some prover passes each round of the check with
a chance above 2^-25, which is below that of each nonce. The check here is the tree of rounds, in which a commitment is its
whole word. One chance for all rounds gives no useful chance for a whole proof, which `Accepted` gives for the hashed check.
The prover is shown to exist, with no cost. The code refuses more: ExpandA past 1,024 draws for one entry of the matrix. -/
def Complete : Prop := (∃ (x : Claim) (sig : ℕ → Bytes), x.Sized ∧ x.Signs sig) ∧
  ∀ (x : Claim) (sig : ℕ → Bytes), x.Sized → x.Signs sig → ∃ y ∈ systems.lookup x.byte.val, ∃ l ∈ y.2.2.head?, ∃ T f,
    (∀ j < #x.signers, signatureOf real (x.key (x.index j)) (x.message (x.index j))
      (.of fun c g => .of fun u => Decode.digit (Decode.blk (slotOf y.1 T j)) (g + 6 * c) u) = sig (x.index j)) ∧
    (x.data y).Holds T ∧ Honest Fields.cm (y.1 + 13) l T f ∧
    (∀ r t, (#x.signers + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ t → f r t = 0) ∧
    ¬ Circuit.Rounds.Prot.Doomed (ENNReal.ofReal (1 / 2 ^ 25 : ℚ)) (fun _ => True)
      (Iop.outerCheck 5 cm (kind y) (x.data y).front fun r t => algebraMap K E2 (f r t))

end Aggregate.Flat
