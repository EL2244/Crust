import Aggregate.High.Statement.Outer
import Aggregate.Honest.Statement.Complete

/-! # The outer verifier near category 3 accepts proofs for witnesses -/

noncomputable section
namespace Aggregate.High
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Hashed
open Aggregate.Outer (bytesOf)

/-- The check on an aggregate that ends with the words of `π`. -/
def opened (F : Fixed) : ProofSystem Claim :=
  ((engine F).system F).apart () fun x π => { x with bytes := x.bytes ++ bytesOf π }
/-- **Completeness on the hash.** Let the bytes end with the accumulated claim, and let the relation have a witness. Then
some prover makes at most 2^32 calls and writes proof words that the check accepts with chance at least `1 - 2^-38`. The
prover is shown to exist, and it is not the prover of the code. The check leaves out the code's tests on the form of the
commitment, the length of the aggregate, the weight of the signers and coins that are zero, which may still refuse the
proof. That valid signatures give a witness is not proved.
It fails for some, since the circuit cuts SampleInBall. -/
def Complete : Prop := ∀ F (x : Claim) w, x.bytes.length = 1 + (KeyLists.listSize x.shown + 7) / 8 + 8 * 2236 →
  Relation F x w → Completes (opened F) x (2 ^ 32) (1 / 2 ^ 38)

end Aggregate.High
