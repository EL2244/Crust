import Aggregate.Honest.Statement.Sample

/-! # The witness in the kernel: the statement -/

namespace Aggregate.Honest.Kernel
open Aggregate.Iop Aggregate.Hashed Aggregate.Outer Aggregate.Honest.Sample
open Aggregate.Iop.Mod.Fidelity.End (fixed)

/-- Let these bytes be the list of system 18, and let its key be words 2 to 8 of the sample's statement. Then the outer
relation has a witness on the sample, and in the random oracle model some prover with at most 2^34 calls is accepted with
chance at least `1 - 2^-35`. The list is free here, and short lists that no code ships meet this
too. The lemmas `Kernel.met` and `Kernel.shown` give this from tests on packed data that the kernel can run. The script run/aggregate-sample.sh, whose record is
run/aggregate-sample.last, writes modules into a temporary folder, has the kernel run these tests and so prove this at the list 16.trw, which
systems 16 and 18 share (SHA-256 5d37aefca07c46580df5d4e6519a4b356e8bfa28b249aeef27aa1d48a18e09af). This does not show that the key is the code's, that the header registers real keys,
that signatures are valid, that the code's own proof is accepted, or the same for the other systems. -/
def Shown (list : List UInt8) : Prop := ∀ F₀ file P sol, file 18 = list →
  (∀ i : Fin 7, F₀.key 18 i = (words.getD (2 + i) 0).toFin) → let F := fixed F₀ file P sol
  (∃ w, Relation F claim w) ∧ Completes (opened F) claim (2 ^ 34) (1 / 2 ^ 35)

end Aggregate.Honest.Kernel
