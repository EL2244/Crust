import Aggregate.Flat.Statement.Complete
import Aggregate.Flat.Statement.Digest
import Aggregate.Flat3.Statement
open Aggregate.Circuit Aggregate.Iop.Fields

/-! # Valid signatures and a digest of their digits give a proof that can pass

The claims here are controls: one chance for all rounds bounds no honest chance of the whole check, and their provers are
shown to exist, with no cost. The claims on the hashed checks give that chance. Such signatures exist (`Complete`), and
the witnesses have one signer. -/

noncomputable section
namespace Aggregate.Flat
open Common Finset Aggregate.Iop Aggregate.Reader Digest.Family
open Aggregate.Circuit.Rounds.Prot (Doomed)
open Aggregate.Iop.Fields (K E2 E4)
open Fips204 (real ml65 verifyInternal)

/-- The digest is the sum for the digits `d`, whole or without its low 19 and 33 bits. -/
def Shown.Sums (x : Shown) (T : Table) (d : ℕ → Digits flatRing) : Prop :=
  x.ct.length = digestWords x.rounded ∧ ∀ h v, ∃ τ : ℕ, τ < (if x.rounded then 2 ^ ![19, 33] h else 1) ∧
    x.value (half h) 0 v + τ = (∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (d i)) (half h) 0 v
/-- Slot `j` meets the circuit and the ring rows, is zero after the message representative, and its digits unpack to the
signature of signer `j`, as in the conclusion of `Fills`. -/
def Claim.Filled (x : Claim) (sig : ℕ → Bytes) (z : ℕ → ℕ → Compact.W) : Prop := ∀ j < #x.signers, circuit.check (z j) ∧
  (∀ y, (x.data y).Mu j (z j) ∧ (x.data y).Ring j (z j)) ∧ (∀ i, 8184 ≤ i → z j i = 0) ∧
  unpack (x.key (x.index j)) (x.message (x.index j)) (digitsOf (Decode.blk (z j))) = sig (x.index j)
/-- Signatures that the standard's verifier accepts, with SampleInBall reading 264 bytes at most, give such slots. For
any such slots `z`, the digits `d` that they hold have a digest, and `P` holds for each such digest. A signature may have
more than one vector of digits, and this holds for each. The code refuses more: ExpandA past 1,024 draws for one entry, two signers with
one address, and short matrices. -/
def Filling (P : Table → Shown → (ℕ → ℕ → Compact.W) → Prop) : Prop :=
  (∀ (x : Claim) (sig : ℕ → Bytes), x.Sized → x.Signs sig → ∃ z, x.Filled sig z) ∧
  ∀ T (x : Claim) (sig : ℕ → Bytes) (z : ℕ → ℕ → Compact.W), x.Sized → x.Signs sig → x.Filled sig z →
    let d (i : ℕ) := digitsOf (Decode.blk (z (x.rank i)))
    (∃ ct, Shown.Sums ⟨x, ct⟩ T d) ∧ ∀ ct, Shown.Sums ⟨x, ct⟩ T d → P T ⟨x, ct⟩ z
/-- The same, for a claim that does not read the slots. -/
def Honestly (P : Table → Shown → Prop) : Prop := Filling fun T x _ => P T x

/-- **The rounds at 142 bits.** Some table with the given slots is a witness, its codeword `f` is zero on the columns that
are not sent, and some prover passes each round with a chance above 2^-25. A commitment is its whole word. -/
def DigestComplete : Prop := Filling fun T x z => ∃ y ∈ (withDigest T).systems.lookup x.byte.val, ∃ l ∈ y.2.2.head?, ∃ W f,
  (∀ j < #x.signers, slotOf y.1 W j = z j) ∧ (x.data T y).Holds W ∧ Honest Fields.cm (y.1 + 13) l W f ∧
  (∀ r t, (x.slots + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ t → f r t = 0) ∧
  ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 25 : ℚ)) (fun _ => True)
    (Iop.outerCheck 5 Reader.cm (kind y) (x.data T y).front fun r t => algebraMap K E2 (f r t))
end Aggregate.Flat

namespace Aggregate.Flat3
open Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Flat
open Aggregate.Iop.Fields (K E4)
/-- **The rounds at category 3.** Some table `a` with the given slots is a witness, it lies on the columns that are sent,
`f` commits it, and some prover passes each round with a chance above 2^-23. A commitment is its whole word. -/
def Complete : Prop := Filling fun T x z => ∃ y ∈ systems.lookup (byte x).val,
  let S := digestOf y T #x.signers (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct
  ∃ a f, (∀ j < #x.signers, y.slot a j = z j) ∧ Witness S (y.slot a) ∧ On y.group (range (y.cols S.s)) a ∧
    Commits cm y.group (range (y.cols S.s)) a f ∧
    ¬ Rounds.Prot.Doomed (ENNReal.ofReal (1 / 2 ^ 23 : ℚ)) (fun _ => True)
      ((Iop.after (first nine five S) (rest y S)).tree fun _ r t => algebraMap K E4 (f r t))
end Aggregate.Flat3
