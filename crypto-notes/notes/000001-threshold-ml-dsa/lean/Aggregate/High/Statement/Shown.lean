import Aggregate.High.Statement.Sample
import Aggregate.High.Statement.SampleData
import Aggregate.RingForm.Statement.SampleData

/-! # A witness at system 63, on an aggregate of the prover's code -/

namespace Aggregate.High.Sample
open Aggregate.Iop Aggregate.Hashed

/-- The claim: system 63, the signers 0 and 2, the message of the ring form's sample, the digest and the accumulated claim. -/
def claim : Claim :=
  let com := Reader.cut (header.map (·.toFin))
  ⟨com, com, RingForm.Sample.message, 63 :: 5 :: parts.flatMap (Fips204.Witness.hex 1376)⟩

/-- Let these bytes be the list of system 63, and let its key be that of the sample. Then the relation has a witness on the claim, and some prover,
not the code's, is accepted. The list is free here, and registration is not tested. The script run/aggregate-sample-high.sh proves this in the kernel
at the list 61.trw. -/
def Shown (list : List UInt8) : Prop := ∀ F₀ file, file 63 = list → (∀ i : Fin 7, F₀.key 63 i = (key.getD i 0).toFin) →
  let F := fixed F₀ file
  (∃ w, Relation F claim w) ∧ Completes (opened F) claim (2 ^ 32) (1 / 2 ^ 38)

end Aggregate.High.Sample
