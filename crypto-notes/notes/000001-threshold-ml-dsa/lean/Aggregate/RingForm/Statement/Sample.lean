import Aggregate.Honest.Statement.TestMeaning
import Aggregate.RingForm.Statement.Circuit
import Aggregate.RingForm.Statement.Complete
import Aggregate.RingForm.Statement.SampleData

/-! # A witness at system 19 of the ring form, on an aggregate of the prover's code

The statement reads no key and no signature, and the list and the table are free in it. The script run/aggregate-forms.sh runs the test on the list 17.trw of system 19
(SHA-256 a695189542a4b4765b4e3661bff923671191c37fbbbe9ea73001c09874eac379) and the prover's table
(0e3158fe598a133486bc4959b2196e806b3698d312c10cf19492193afcd67ed6). -/

noncomputable section
namespace Aggregate.RingForm.Sample
open Aggregate.Iop Aggregate.Reader Aggregate.Hashed Aggregate.Honest Aggregate.RingForm.Outer

/-- The claim: a list of two pairs, system 19, one inner proof for indices 0 and 2, and the free words of the accumulated
claim. -/
def claim : Claim :=
  let com := cut (header.map (·.toFin))
  ⟨com, com, .each [[(0, message), (2, message)]], 19 :: 0 :: 5 :: Aggregate.Outer.bytesOf
    (((List.range 45).filter (· ∉ [0, 24])).flatMap fun i => ((words.drop (32 + 4 * i)).take 4).map (·.toFin))⟩

/-- **A witness at the matrices of the list.** Let the system's key be that of the sample. If the test passes on the list of terms and
a table, then the table meets the relation, so some prover is accepted on this claim. The script run/aggregate-forms.sh runs the test as compiled code, on the
shipped list and the prover's table, and run/aggregate-forms.last records a pass. This run is no part of the theorem. -/
def Witnessed : Prop := ∀ F₀ file P sol W, (∀ i : Fin 7, F₀.key 19 i = (words.getD (2 + i) 0).toFin) → test (file 19) W = true →
  let F := fixed F₀ file P sol
  Relation F claim (Run.tableOf W) ∧ Completes (opened F) claim (2 ^ 34) (1 / 2 ^ 35)

/-- **The same with no test.** Let these bytes be the list of system 19, and let its key be that of the sample. Then the relation has a witness on the
claim, and some prover is accepted. The list is free here. The script run/aggregate-sample-ring.sh proves this in the kernel at the list 17.trw. -/
def Shown (list : List UInt8) : Prop := ∀ F₀ file P sol, file 19 = list →
  (∀ i : Fin 7, F₀.key 19 i = (words.getD (2 + i) 0).toFin) → let F := fixed F₀ file P sol
  (∃ w, Relation F claim w) ∧ Completes (opened F) claim (2 ^ 34) (1 / 2 ^ 35)

end Aggregate.RingForm.Sample
