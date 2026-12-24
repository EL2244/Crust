import Aggregate.Honest.Statement.Complete
import Aggregate.RingForm.Statement.Outer

/-! # The check of the ring form accepts proofs for witnesses -/

noncomputable section
namespace Aggregate.RingForm.Outer
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Hashed
open Aggregate.Outer (bytesOf)

/-- The check on an aggregate that ends with the words of `π`. -/
def opened (F : Fixed Nw) : ProofSystem Claim :=
  (system F).apart () fun x π => { x with bytes := x.bytes ++ bytesOf π }
/-- **Completeness on the hash.** Let the header be well formed, let the bytes end with the accumulated claim, and let the
relation of the matrices have a witness. Then some prover makes at most 2^34 calls and writes proof words that the check
accepts with chance at least `1 - 2^-35`. The prover is shown to exist and is not the code's. That valid signatures give a
witness is not proved. It fails for some, since the circuit cuts SampleInBall. -/
def Complete : Prop := ∀ F sol (x : Claim) w, let G := pinned F (X F) sol
  Opens x.com → x.bytes.length = 1 + (X F).k x.cls * entryLen (listSize x.com) + 32 * (cz ((X F).shape x.cls) + 24) →
  Relation G x w → Completes (opened G) x (2 ^ 34) (1 / 2 ^ 35)

end Aggregate.RingForm.Outer
