import Aggregate.Circuit.Statement.Fidelity.Opening
/-! # The opening of the inner proof for unregistered keys, in the outer circuit

This module defines how the outer circuit records the opening of an inner proof for unregistered keys. The steps are
those of section 9 of specs/aggregate-inner-proof.md. They differ from the form for registered keys in one number:
group 1 has seven claims, as section 5 of specs/unregistered-keys.md states. All other steps come from
the imported definitions of the opening. -/

namespace Aggregate.Iop.Fidelity.Opening.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths
open Aggregate.Iop.Fidelity.Top (Weights PcsClaim)

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- This reduction of group 1 (section 9 of specs/aggregate-inner-proof.md) requires exactly seven claims `cs`, each with
column weights that fit `S.g1.kappa` bits, bit weights that fit 6 bits and a row point of `S.g1.logMsg` coordinates.
It batches their values with a challenge `u`, runs plain rounds on the row, column and bit variables in this order,
and reads a list `s` of 64 elements. It tests the running claim left by these rounds against the weights of `cs` and
the list `s` by `alignment`, then returns the result of the ring switch `switch` at the row point followed by the
column point. -/
def reduce1 (S : Sched) (cs : List (PcsClaim R)) : T R (Red R) := do
  lift (need (cs.length == 7 && cs.all fun c =>
    fitsW S.g1.kappa c.wCol && fitsW 6 c.wBit && c.pRow.length == S.g1.logMsg))
  let u ← chal O
  let h ← lift (batch O u (cs.map (·.value)))
  let pr ← plain O h S.g1.logMsg
  let pc ← plain O pr.1 S.g1.kappa
  let ps ← plain O pc.1 6
  let s ← readList O 64
  lift (alignment O u ps.1 pr.2 pc.2 ps.2 s cs)
  switch O S S.g1.kappa (pr.2 ++ pc.2) s

variable (salt : Nat → Lc R)

/-- This verifier of the opening takes the caps `c1`, `c2`, `c3` of the oracles O1, O2, O3, the one claim `c` of group 0
and the claims `cs` of group 1. It requires `S.ok`, that the column and bit weights of `c` are each given by a point,
and that each cap has 7 * 2^b words, where b is `capBits` of its group's queries and depth (row bits plus rate). It
reduces group 0 by `reduce0` and group 1 by `reduce1`, runs `tape`, and returns the result of `closing` on `salt`, the
caps, the two reductions and the output of `tape`. -/
def verify (S : Sched) (c1 : List (Lc R)) (c : PcsClaim R) (c2 c3 : List (Lc R))
    (cs : List (PcsClaim R)) : T R (Out R) := do
  let w := fun (g : Grp) => 7 * 2 ^ capBits g.queries (g.logMsg + g.rate)
  lift (do
    need (S.ok && (pointOf c.wCol).isSome && (pointOf c.wBit).isSome)
    need (c1.length == w S.g0 && c2.length == w S.g1 && c3.length == w S.g1)
    flush O)
  let g0 ← reduce0 O S ((pointOf c.wCol).getD []) ((pointOf c.wBit).getD []) c.pRow c.value
  lift (flush O)
  let g1 ← reduce1 O S cs
  let t ← tape O S
  lift (closing O salt S c1 [c2, c3] g0 g1 t)

end Aggregate.Iop.Fidelity.Opening.Any
