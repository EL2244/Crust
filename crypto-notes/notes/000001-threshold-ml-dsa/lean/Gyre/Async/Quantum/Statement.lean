import Gyre.Async.Quantum.Statement.Attackers
import Gyre.Async.Quantum.Statement.Joined
import Gyre.Async.Quantum.Statement.Solvers
/-! # One claim for each quantum adversary

This module states one claim for each quantum adversary. For each adversary within its counts and each η, some program
stands for the adversary within η and meets the bound. The module gives the claim in two forms, `Ideal.Whole` and
`Real.Whole`.

In each form, `Enters` gives the adversary's own probability in each game. `Made` lists the solvers of the bound as
they are built. The list is taken to be complete by reading the terms; the module does not prove this.

Both the program and the sets of inputs past which the bound holds change with η. The module also takes as read that
the games of the problems keep their state at a call of the hash, as `Gyre.Async.Quantum.Statement.Rule` states.

The headers of `Gyre.Async.Quantum.Statement.Attackers` and `Gyre.Async.Quantum.Statement.Solvers` give the limits of
the claim. Here the hash on `ω` is an input that each solver draws whole, so the forms to cite are those of
`Quantum/Statement/Seeded` and `Quantum/Statement/HashedSeeded`. -/
open Common
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Game
variable (L : Type) [Field L] [Algebra Fq L] [Fintype L]
/-- This is the whole claim for quantum adversaries in the ideal form. It holds when three conditions hold together:

- `Ideal.Enters L` holds.
- `Ideal.Made L` holds.
- The condition on every adversary below holds.

The condition covers every setup `p`, every `H` and `Ex`, every adversary `A : Ideal.Foe L`, every set of counts `j q
d h a`, and every number of passes `passes`. Suppose that `p.Ok` and `Digests.Blind p` hold, that `passes` is at least
6, and that `A` stays within the counts `Ideal.Counts A j q d h a`. Then `A.Joined` holds with the oracle
`Rule.oracle`, the same counts, and the bound `Ideal.Holds p H Ex q d h a passes`. -/
def Ideal.Whole : Prop := Ideal.Enters L ∧ Ideal.Made L ∧ ∀ (p : Setup L) H Ex (A : Ideal.Foe L) j q d h a passes,
  p.Ok → Digests.Blind p → 6 ≤ passes → Ideal.Counts A j q d h a →
  A.Joined Rule.oracle j q d h a (Ideal.Holds p H Ex q d h a passes)
/-- This is the whole claim for quantum adversaries in the real form. It holds when three conditions hold together:

- `Real.Enters L` holds.
- `Real.Made L` holds.
- The condition on every adversary below holds.

The condition covers every setup `p`, every `H` and `Ex`, every adversary `A : Real.Foe L`, every set of counts `j q d
h a`, and every number of passes `passes`. Suppose that `p.Ok` holds, that `passes` is at least 6, and that `A` stays
within the counts `Real.Counts A j q d h a`. Then `A.Joined` holds with the oracle `Hashed.oracle`, the same
counts, and the bound `Real.Holds p H Ex q d h a passes`. Unlike `Ideal.Whole`, this form does not assume
`Digests.Blind p`. -/
def Real.Whole : Prop := Real.Enters L ∧ Real.Made L ∧ ∀ (p : Setup L) H Ex (A : Real.Foe L) j q d h a passes,
  p.Ok → 6 ≤ passes → Real.Counts A j q d h a → A.Joined Hashed.oracle j q d h a (Real.Holds p H Ex q d h a passes)
end Gyre.Async.Quantum
