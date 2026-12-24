import Aggregate.Circuit.Statement.Fidelity.Transcript
/-! # Size bounds on the inputs of a recorded circuit run

This module defines checks on list lengths, and on no values, in a recorded run of the outer circuit for the ring
digest (section 1 of specs/two-layer-variants.md). `shortLog` bounds the ended rounds of a transcript of the
inner hash: their count, the calls of the permutation in each round and the words each call absorbs. `shortPath`
bounds the length of a hashed row and the count and lengths of the further inputs along its path. `RingForm.Rec.small` applies
these bounds to each inner proof's path, transcript and opened rows, of which it allows at most 512, and to the
transcript of the fold of claims (section 8 of specs/aggregate-proof-system.md). It returns false unless
`RingForm.Rec.circuitOf` gives the system byte a circuit. -/

namespace Aggregate.Iop.Fidelity.Built

/-- `shortLog t` holds if the ended rounds of the transcript `t` are short. The ended rounds are the log of `t`, without
its first entry when `t.drawn` is false. There must be 1 to 1,024 of them, each with 1 to 2^16 - 1 calls of the
permutation, and each call must absorb at most 16 words. -/
def shortLog {R : Type} (t : Transcript.Tr R) : Bool :=
  let e := if t.drawn then t.log else t.log.tail
  e.all (!·.isEmpty) && !e.isEmpty && decide (e.length ≤ 1024) &&
    e.all fun r => decide (r.length < 2 ^ 16) && r.all fun b => decide (b.length ≤ 16)

/-- `shortPath row kids` holds if the hashed input `row` has fewer than 2^24 words. It also requires at most 32 further
inputs in `kids` along its path, each with fewer than 2^24 words. -/
def shortPath {α : Type} (row : List α) (kids : List (List α)) : Bool :=
  decide (row.length < 2 ^ 24) && decide (kids.length ≤ 32) && kids.all fun w => decide (w.length < 2 ^ 24)

end Aggregate.Iop.Fidelity.Built
