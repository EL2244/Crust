import Rep3.Spec.Circuit
import Rep3.Spec.Party
/-! # What the costs of a netlist count. The proof is in `Rep3/Circuit/Messages.lean`. -/
namespace Faest.Rep3

/-- The lengths of the two messages with which a process starts. -/
def sentLengths {α : Type} : Proc α → Option Nat × Option Nat
  | .round a b .. => (a.map (·.length), b.map (·.length))
  | _ => (none, none)

/-- For the products of `N`, each party of `Party.lean` sends `N.bits` bits, in `N.rounds` rounds: the lengths that the steps declare add up
to that, and the strings sent have these lengths. -/
def CostsCountMessages : Prop := ∀ (N : Netlist) (S : Three.Settings) before i, Arranges N (byRound N) →
  let steps := S.opsFrom before (byRound N)
  (steps.map fun op => (op.sizeToPrev i).getD 0 + (op.sizeToNext i).getD 0).sum = N.bits ∧
    steps.countP (fun op => (op.sizeToPrev i).isSome || (op.sizeToNext i).isSome) = N.rounds ∧
    ∀ op ∈ steps, ∀ input own nxt l, sentLengths ((Three.Member.mk S i input own nxt).steps (fun _ => .stop) [op] l) =
      (op.sizeToPrev i, op.sizeToNext i)

end Faest.Rep3
