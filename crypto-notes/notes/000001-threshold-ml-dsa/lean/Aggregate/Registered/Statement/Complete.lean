import Aggregate.Flat.Statement.DigestComplete
import Aggregate.Half.Statement
import Aggregate.Registered.Statement
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.MessageClaim

/-! # Controls on the rounds for the half form and the registered form

One chance for all rounds bounds no honest chance of the whole check. -/

noncomputable section
namespace Aggregate.Half
open Common Finset Aggregate.Iop Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)
/-- Slot `j` is not zero, lies in the planes of `z` and of the remainder and the one word after them, has digits that give the vector `v` of signer `j`,
and meets the ring rows. -/
def Filled (T : Flat.Table) (x : Flat.Claim) (w₁ : ℕ → Bytes) (v : ℕ → Fin 5 → Fin 256 → ℤ) (z : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ j < #x.signers, z j ≠ 0 ∧ (∀ i, ¬ (7168 ≤ i ∧ i ≤ 8048) → z j i = 0) ∧
    vector (Flat.digitsOf (Decode.blk (low (z j)))) = v (x.index j) ∧ ∀ y ct, (dataOf y T #x.signers (fun j => x.key (x.index j))
      (fun j => Shown.tilde ⟨⟨x, ct⟩, w₁⟩ (x.index j)) (fun j => w₁ (x.index j)) ct).Ring j (z j)
/-- **A control on the rounds.** Triples that the relaxed verifier accepts give such slots. For any such slots, their
digits have a digest, and for each such digest some table with these slots is a witness, and some prover passes each round
with a chance above 2^-23. A commitment is its whole word, and the prover is shown to exist, with no cost. By
`Relaxes`, valid signatures give such triples, and one from a test vector of the standard exists. The code also refuses an
ExpandA past 1,024 draws for one entry, two signers with one address, and short matrices. -/
def Complete : Prop :=
  let Given (x : Flat.Claim) (w₁ : ℕ → Bytes) (v : ℕ → Fin 5 → Fin 256 → ℤ) :=
    x.Sized ∧ ∀ i ∈ x.signers, Relaxed (x.key i) (x.message i) (w₁ i) (v i)
  (∃ x w₁ v, Given x w₁ v) ∧ ∀ T x w₁ v, Given x w₁ v → (∃ z, Filled T x w₁ v z) ∧ ∀ z, Filled T x w₁ v z →
    let d (i : ℕ) := Flat.digitsOf (Decode.blk (low (z (x.rank i))))
    (∃ ct, Flat.Shown.Sums ⟨x, ct⟩ T d) ∧ ∀ ct, Flat.Shown.Sums ⟨x, ct⟩ T d → let x' : Shown := ⟨⟨x, ct⟩, w₁⟩
      ∃ y ∈ systems.lookup x'.byte.val,
      let H := dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x'.tilde (x.index j)) (fun j => w₁ (x.index j)) ct
      ∃ a f : Inner.Tab K, (∀ j < #x.signers, slot y a j = z j) ∧ H.Witness (slot y a) ∧ On (group y) (listed y H.s) a ∧
        Commits cm (group y) (listed y H.s) a (fun r c => f r (stored c)) ∧
        ¬ Prot.Doomed (ENNReal.ofReal (1 / 2 ^ 23 : ℚ)) (fun _ => True)
          ((whole y H).tree fun _ r t => algebraMap K E4 (f r t))
end Aggregate.Half

namespace Aggregate.Registered
open Common Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Flat
open Aggregate.Iop.Fields (K)
open Fips204 (real ml65 verifyInternal)
/-- Each ciphertext of the digest is the sum for the digits of the slots `z`, whole or without its dropped bits. -/
def Claim.Sums (x : Claim) (T : Pairs) (z : ℕ → ℕ → BitVec 64) : Prop :=
  x.ct.length = digestWords x.n x.rounded ∧ ∀ ci < 2 ^ (cutOf x.n).lc, ∀ h, ∀ v < 4096, ∃ τ : ℕ,
    τ < 2 ^ dropped x.n x.rounded h ∧ shownOf x.n x.rounded x.ct ci h v + τ =
      ∑ j ∈ range #x.signers, ∑ t ∈ range 4096, (x.listed T).mat h (x.index j) t *
        let d (a : ℕ) := (cutOf x.n).digit (Decode.blk (z j)) (a % 16 + 16 * ci) (a / 16)
        (if t ≤ v then d (v - t) else -d (v + 4096 - t) : ℤ)
/-- The claim meets the tests, and the standard's verifier accepts each signature, with SampleInBall within the cap of
the message: 264 bytes below 72 bytes of message, and 136 from there on. The code also refuses an ExpandA past 1,024 draws for one entry of the matrix. -/
def Claim.Signed (x : Claim) (sig : ℕ → Bytes) : Prop := x.Sized ∧ ∀ i ∈ x.signers, ∃ b,
  b.ball ≤ capOf x.message ∧ verifyInternal ml65 real b (x.key i) x.message (sig i) = some true
/-- Slot `j` meets the inner slot circuit for the message, is zero after the hash of the key, unpacks to the signature of
signer `j`, and meets the ring rows and the row of `tr` for every class and digest, as the conclusion of `Built.fills`
gives. -/
def Claim.Filled (T : Pairs) (x : Claim) (sig : ℕ → Bytes) (z : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ j < #x.signers, (slotCirc x.message).check (z j) ∧ (∀ i, 8184 ≤ i → z j i = 0) ∧
    unpack (x.key (x.index j)) x.message (digitsOf (Decode.blk (z j))) = sig (x.index j) ∧ ∀ y ct,
      let P := pubOf y #x.signers x.index ct; (P.flat (x.listed T)).Ring j (z j) ∧ P.Tr (x.listed T) j (z j)
variable {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)]
/-- Valid signatures of keys that have pairs give such slots. For any such slots, their digits have a digest, and for each such digest some table
with these slots is a witness for the registered rows, and some prover passes each round with a chance above 2^-27. A commitment is its
whole word, tree 0 holds the registered rows, and the prover is shown to exist, with no cost. -/
def CompleteAt : Prop := (∀ T (x : Claim) sig, x.Signed sig → (∀ i ∈ x.signers, x.Present T i) → ∃ z, x.Filled T sig z) ∧
  ∀ T (x : Claim) sig z, x.Signed sig → x.Filled T sig z →
    (∃ ct, Claim.Sums { x with ct := ct } T z) ∧ ∀ ct, Claim.Sums { x with ct := ct } T z →
      ∃ y ∈ c.systems.lookup (byte c x).val, let P := pubOf y #x.signers x.index ct
        ∃ (a : Inner.Tab K) (ws : ℕ → ℕ → ℕ → Word), (∀ j < #x.signers, y.1.slot a j = z j) ∧
          Witness c P (x.listed T) (MessageClaim.sw x.message) (y.1.slot a) ∧
          On y.1.t₁.group (range (y.1.cols P.slots)) a ∧ (∀ r j, ws 0 r j = ((x.listed T).leaf x.n r).getD j 0) ∧
          Commits cm y.1.t₁.group (range (y.1.cols P.slots)) a (fun r j => Fields.word (ws 1 r j)) ∧
          ¬ Prot.Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (fun _ => True)
            ((listing c y.1 P (MessageClaim.sw x.message)).tree ws)
/-- **A control on the rounds,** at both categories. Some claim has valid signatures: one signer, with a test vector of the
standard. A chance for each round alone gives no useful chance for a whole proof. -/
def Complete : Prop := CompleteAt three ∧ CompleteAt one ∧ ∃ (x : Claim) (sig : ℕ → Bytes), x.Signed sig
end Aggregate.Registered
