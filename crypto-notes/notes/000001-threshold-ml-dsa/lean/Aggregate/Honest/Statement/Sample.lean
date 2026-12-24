import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Honest.Statement.Complete
import Aggregate.Honest.Statement.SampleData
import Aggregate.Honest.Statement.TestMeaning

/-! # A witness at system 18, on an aggregate of the prover's code

The statement reads no key and no signature, and it covers one system, one inner proof and one message. The list and the
table are free in it. The script run/aggregate-forms.sh runs the test on the shipped list 16.trw (SHA-256 5d37aefca07c46580df5d4e6519a4b356e8bfa28b249aeef27aa1d48a18e09af)
and a table of 688,128 words (ac9b4006f451925a0566877d053a7b30d55d70aeb45b908e957b6194ea12dc04). -/

noncomputable section
namespace Aggregate.Honest.Sample
open Aggregate.Iop Aggregate.Reader Aggregate.Hashed Aggregate.Outer
open Aggregate.Iop.Mod.Fidelity.End (fixed)

/-- The claim: system 18, one inner proof for indices 0 and 2, and the accumulated claim: 45 coordinates and the value,
less three coordinates that are fixed. -/
def claim : Claim :=
  let com := cut (header.map (·.toFin))
  ⟨com, com, .one message, 18 :: 0 :: 5 :: bytesOf (((List.range 46).filter (· ∉ [0, 6, 25])).flatMap fun i =>
    ((words.drop (32 + 4 * i)).take 4).map (·.toFin))⟩

/-- **A witness at the matrices of the list.** Let the system's key be words 2 to 8, which the code pins for it. If the test passes on
the list of terms and a table, then the table meets the outer relation, so some prover is accepted on this claim. That the
test passes on the shipped list and the prover's table is shown by a run of compiled code (run/aggregate-forms.sh, with the record run/aggregate-forms.last),
which is no part of this theorem. `Kernel.Shown` has a run in the kernel (run/aggregate-sample.sh). -/
def Witnessed : Prop := ∀ F₀ file P sol W, (∀ i : Fin 7, F₀.key 18 i = (words.getD (2 + i) 0).toFin) → test (file 18) W = true →
  let F := fixed F₀ file P sol
  Relation F claim (Run.tableOf W) ∧ Completes (opened F) claim (2 ^ 34) (1 / 2 ^ 35)

end Aggregate.Honest.Sample
