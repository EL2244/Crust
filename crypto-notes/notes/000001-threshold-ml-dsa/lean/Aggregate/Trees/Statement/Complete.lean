import Aggregate.Honest.Statement.Complete
import Aggregate.Trees.Statement.Form

/-! # The check of the tree accepts proofs for witnesses -/

noncomputable section
namespace Aggregate.Tree
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Hashed
open Aggregate.Outer (bytesOf)

/-- The check on an aggregate that ends with the words of `π`, with the code's cap on their count. -/
def openProof (F : Fixed) (J : ℕ) : ProofSystem Claim :=
  ((system F J).apart () fun x π => { x with bytes := x.bytes ++ bytesOf π }).within
    fun x (π : List Word) => π.length ≤ More.most x.cls
/-- **Completeness on the hash.** Let the bytes end with the accumulated claim, and let the outer relation have a witness.
Then some prover makes at most 2^34 calls and writes proof words that the check accepts with chance at least `1 - 2^-35`.
The prover is shown to exist and is not the code's. The check leaves out the code's tests on the form of the commitment and of
the message, the caller's policy and the weight of the signers, which may refuse the proof. Middle proofs are not covered, and that valid signatures give a witness is not proved.
It fails for some, since the circuit cuts SampleInBall. -/
def Complete : Prop := ∀ F J (x : Claim) w, x.bytes.length = 2 + (KeyLists.listSize x.com + 7) / 8 + 8 * 184 →
  Relation F J x w → Completes (openProof F J) x (2 ^ 34) (1 / 2 ^ 35)

end Aggregate.Tree
