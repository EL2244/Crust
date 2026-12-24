import Aggregate.High.Statement.Circuit
import Aggregate.High.Statement.Complete
import Aggregate.Honest.Statement.TestMeaning

/-! # A test that a table meets the outer relation near category 3, at the matrices of a list

The list, the key, the claim and the table are free, and a list with no term passes with a table that holds no signature.
Registration is not tested, so the commitment is tied to no keys. The script run/aggregate-forms.sh runs the test on the list 61.trw of system 63
(SHA-256 2f19d0361d4afa5eb20d46da5cd6c9f2bd8eacd960cd62f60b80220a1d62dd2f) and a table of 655,360 words, in a file with the
sum 322e4bcd39b20030c00a1f313f68fd7fdab6e91ad185a124faffb585a166a04c. -/

namespace Aggregate.High
open Aggregate.Iop Aggregate.Iop.Fidelity.Tie Aggregate.Hashed Aggregate.Honest

instance (x : Claim) (n : ℕ) : Decidable (x.Fits n) := by unfold Claim.Fits; infer_instance
/-- The test on a claim whose bytes end with the accumulated claim, the list of terms of its system, and a table. It reads
the key of `F` alone. -/
def passes (F : Fixed) (x : Claim) (list : List UInt8) (W : Array UInt64) : Bool :=
  match systems.lookup x.cls.val, Fidelity.Tie.read list with
  | some (n, y), some L =>
    let ly : Lay := ⟨y.ly.mu, y.ly.lu, y.ly.nn, y.ly.nb, y.ly.na, y.ly.mi, y.ly.sl, y.ly.cut, y.MU, y.M, y.lty⟩
    let st := (x.statement F y).map UInt64.ofFin
    decide (x.shown.1 = x.com.1 ∧ x.bytes.length = 1 + (KeyLists.listSize x.shown + 7) / 8 + 8 * 2236 ∧ x.Fits n) &&
      Run.witness ly W L 0 st && Run.claim ly L 0 0 (fun _ _ _ => 0) st
  | _, _ => false

/-- **A witness at the matrices of the list.** If the test passes, the table meets the relation, so some prover is accepted on
the claim. The script run/aggregate-forms.sh runs the test as compiled code, on an aggregate and a table of the prover's code, and run/aggregate-forms.last
records a pass. This run is no part of the theorem. -/
def Witnessed : Prop := ∀ F₀ file x W, passes F₀ x (file x.cls.val) W = true → let F := fixed F₀ file
  Relation F x (Run.tableOf W) ∧ Completes (opened F) x (2 ^ 32) (1 / 2 ^ 38)

end Aggregate.High
