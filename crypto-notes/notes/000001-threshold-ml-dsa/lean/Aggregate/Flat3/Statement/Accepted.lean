import Aggregate.Flat.Statement.Prover
import Aggregate.Registered.Statement.Complete
open Aggregate.Iop.Fields

/-! # Completeness on the hash for the whole, half and registered forms

Some prover calls the oracle, and the check accepts its proof (`Completes`, which states the limits). Its calls are
counted and its other work is not. It is shown to exist, and it is not the prover of the code. The prover in the proofs
hashes each tree in full, makes at most 2^(g + 6) tries for a nonce of `g` bits and does not restart, but the claims do
not say so. The claim on the half form stands at the fixed SHAKE. -/

noncomputable section
namespace Aggregate
open Common Finset Aggregate.Iop Aggregate.Hashed Aggregate.Flat

/-- **The whole form.** For valid signatures of signers with distinct addresses and for their digest, some prover makes
at most 2^30 calls, and its proof is refused with chance 2^-43 at most. -/
def Flat3.OnHash : Prop := Honestly fun T x => Set.InjOn (fun i => addr (x.key i)) x.signers →
  Completes Flat3.system (T, x) (2 ^ 30) (1 / 2 ^ 43)

/-- **The half form,** for triples that the relaxed verifier accepts, any slots for them and each digest of their digits. -/
def Half.OnHash : Prop := ∀ T (x : Claim) w₁ v z ct, x.Sized → Set.InjOn (fun i => addr (x.key i)) x.signers →
  (∀ i ∈ x.signers, Half.Relaxed (x.key i) (x.message i) (w₁ i) (v i)) → Half.Filled T x w₁ v z →
  Shown.Sums ⟨x, ct⟩ T (fun i => digitsOf (Decode.blk (Half.low (z (x.rank i))))) →
  Completes Half.system (T, ⟨⟨x, ct⟩, w₁⟩) (2 ^ 30) (1 / 2 ^ 43)

/-- **The registered form,** for valid signatures, any slots for them and a claim whose digest is that of their digits. The
prover also makes the calls of registration, and at most 2^33 calls in all at category 3 and 2^34 at category 1. -/
def Registered.OnHash : Prop :=
  let At {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)] (n : ℕ) :=
    ∀ T (x : Claim) sig z, x.Signed sig → x.Filled T sig z → x.Sums T z → Completes (system c) (T, x) n (1 / 2 ^ 43)
  At three (2 ^ 33) ∧ At one (2 ^ 34)
/-- **So valid signatures are served.** If the signers' keys have pairs and SampleInBall ends within the cap, some digest
and some prover pass. -/
def Registered.Served : Prop :=
  let At {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)] (n : ℕ) :=
    ∀ T (x : Claim) sig, x.Signed sig → (∀ i ∈ x.signers, x.Present T i) →
      ∃ ct, Completes (system c) (T, { x with ct := ct }) n (1 / 2 ^ 43)
  At three (2 ^ 33) ∧ At one (2 ^ 34)

end Aggregate
