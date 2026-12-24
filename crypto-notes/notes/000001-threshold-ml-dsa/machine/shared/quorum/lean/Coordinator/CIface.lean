import Coordinator.DisputeCoord
/-! What the join asks of the programs of the coordinator in a dispute. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Lang Classical

/-- The coordinator in a dispute follows DisputeCoord. Without a case it calls nobody and is over. -/
structure Sits (R : Coordinator) (Rep : Option (Case × DisputeCoord) → Store → Prop) : Prop where
  «open» : ∀ O inp file, IsBytes inp → IsBytes file → let z : Store := (.replicate (2 ^ 20) 0, []); let l := marks O R.open [z.1, z.2, inp, file, [], []]
    (∀ c : Case, c.Reads inp file → Did z l [] (Rep (some (c, {})))) ∧ ((¬ ∃ c : Case, c.Reads inp file) → Did z l [] (Rep none))
  take : ∀ O o, Tied O o → ∀ x z a k, Rep x z → IsBytes a → k < 128 →
    Did z (marks O R.take [z.1, z.2, a, [k], [], []]) [] (Rep (x.map fun x => (x.1, x.2.take o x.1 k a)))
  next : ∀ O x z b, Rep x z → b < 256 → let y := x.map fun x => (x.1, x.2.next x.1 (b = 1))
    Did z (marks O R.next [z.1, z.2, [b], [], [], []]) (y.elim [0, 0, 1] (·.2.report)) (Rep y)
  call : ∀ O x z k b, Rep x z → k < 128 → b < 256 → Did z (marks O R.call [z.1, z.2, [k, b], [], [], []])
    (x.elim [] fun x => (x.2.dial x.1 k).2) (Rep (x.map fun x => (x.1, (x.2.dial x.1 k).1)))
  bytes : ∀ x z, Rep (some x) z → ∀ k, k < 128 → IsBytes (x.2.dial x.1 k).2
  key : ∀ x z, Rep (some x) z → x.2.key = cut z.1 192 64
  cost : ∀ p ∈ [R.open, R.take, R.next, R.call], ∃ n, n < 2 ^ 24 ∧ p.cost = some n
end Threshold.Moulin.Out
