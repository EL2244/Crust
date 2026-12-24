import Aggregate.Circuit.Statement.Fidelity.BoolTop
import Aggregate.Circuit.Statement.Fidelity.Fold
import Aggregate.Circuit.Statement.Fidelity.Link
import Aggregate.Circuit.Statement.Fidelity.Parameters
/-! # The complete outer circuit

This module gives parts of the outer circuit of section 5 of specs/aggregate-proof-system.md for two forms: the ring digest
form of section 1 of specs/two-layer-variants.md, and a form whose inner proofs take one message. It collects the
inner verifier's parts, from sections 6 to 9 of specs/aggregate-inner-proof.md, into one record for a size class. It
defines an outer circuit by its size class, the height of the tree of shards, its count of inner proofs, the first
statement word after the accumulator and its stack of tables. It gives the circuit's dimensions and the value CZ of
section 8 of specs/aggregate-proof-system.md. It records one inner verifier in each form and the whole circuit in the ring digest form. It gives the form and
the circuit of each system byte in `oneMessageBytes`
or `ringBytes`, and none for any other byte. -/
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Opening

namespace Aggregate.Iop.Fidelity.All

open Aggregate.Iop.Fidelity.Pins

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R)

/-- The parts of the inner verifier for the size class `c`, as the outer circuit records them. Section 6 of specs/aggregate-inner-proof.md gives `draw`, `r1`
and `rows`, section 7 gives `link`, `pushLinks` and `linkEval`, section 8
gives `boolean`, and section 9 gives `opening`. The flag `each` goes to `boolean` alone, and it is true for the ring
digest form and false for the form whose inner proofs take one message. -/
def parts (c : Cls) (each : Bool) : Top.Parts R (Link.Point R) (Out R) where
  draw := Rows.draw O c.rows
  r1 := Rows.r1 O c.rows
  link := Link.verify O c.n
  rows := Rows.rows O c.rows
  pushLinks := Link.pushLinks O c.n
  linkEval := Link.linkEval O
  boolean := boolean O lb (words O) c.n 7 each
  opening := verify O (salt O) c.sched

/-- An outer circuit. The field `c` holds the size class of its inner proofs, `height` the height ht of the tree of
shards, and `k` the count of inner proofs, which is 1 or 4 in `circuits`. The field `payload` holds the index of the
first statement word after the accumulator, and `S` holds the sizes of the stack of tables, which are MU, MR and 4 in
`circuits`. -/
structure Circuit where
  c : Cls
  (height k payload : Nat)
  S : Stack

/-- The dimensions of the circuit `x`. They are, in order, the height of the tree of shards, the count 2^nu / 64 of bitmap
words for each inner proof, the count `x.k` of inner proofs, the length `x.c.coms` of the commitment to the key table,
the index `x.payload` of the first statement word after the accumulator, and the descriptor prefix `x.c.descPre` of
the size class. -/
def Circuit.dims (x : Circuit) : Dims :=
  ⟨x.height, 2 ^ x.c.n / 64, x.k, x.c.coms, x.payload, x.c.descPre⟩

/-- The value `CZ` of section 8 of specs/aggregate-proof-system.md, computed as the larger of 19 and nu + 9. Column
coordinates below it are free in the fold of claims, and those from it up to `MU` are fixed to 0. -/
def Circuit.cz (x : Circuit) : Nat := max 19 (x.c.n + 9)

/-- The six circuits that both forms share: one and then four inner proofs, for nu = 8, 10 and 12 in turn. Each entry
holds the size class, the height of the tree of shards, the count of inner proofs, the first statement word after the
accumulator (36 + 4 NV) and the stack (MU, MR, 4). The stacks are those of the table of layouts in section 1 of specs/two-layer-variants.md. -/
def circuits : List Circuit :=
  [⟨c8, 0, 1, 212, 20, 18, 4⟩, ⟨c8, 0, 4, 232, 22, 21, 4⟩, ⟨c10, 0, 1, 216, 20, 19, 4⟩,
    ⟨c10, 0, 4, 232, 22, 21, 4⟩, ⟨c12, 2, 1, 220, 21, 19, 4⟩, ⟨c12, 2, 4, 232, 22, 21, 4⟩]

/-- The system bytes of the form whose inner proofs take one message. Pair i holds the two bytes that share circuit i of
`circuits`. -/
def oneMessageBytes : List (Nat × Nat) := [(185, 187), (189, 191), (231, 233), (235, 237), (247, 249), (251, 253)]
/-- The system bytes of the ring digest form, as section 1 of specs/two-layer-variants.md lists them. Pair i holds the two
bytes, one for each parameter set, that share circuit i of `circuits`. -/
def ringBytes : List (Nat × Nat) := [(17, 19), (21, 23), (113, 115), (117, 119), (25, 27), (121, 123)]

/-- The recorder of one inner verifier in the circuit `x`, for the form whose inner proofs take one message. It runs
`Top.verify` under the salt `salt O` on the message words `lanes`, the commitment `com` to the key table and the
bitmap `bits`, with an empty message digest. It ignores its argument of type `Nat`. -/
def verifyRing (x : Circuit) (_ : Nat) (lanes com bits : List (Lc R)) :=
  Top.verify O (salt O) (x.c.top false x.S) (parts O lb x.c false) lanes [] com bits

/-- The recorder of one inner verifier of the ring digest form in the circuit `x`. It runs `Top.verify` under the salt
`salt O` on the message digest `digest`, the commitment `com` to the key table and the bitmap `bits`, with an empty
list of message words. It ignores its argument of type `Nat`. -/
def verify77 (x : Circuit) (_ : Nat) (digest com bits : List (Lc R)) :=
  Top.verify O (salt O) (x.c.top true x.S) (parts O lb x.c true) [] digest com bits

/-- The recorder of the whole outer circuit `x` in the ring digest form. It runs `outerRows` on the dimensions and the
stack of `x`, with `verify77` as the inner verifier and `Fold.fold` as the fold of claims. The fold takes `x.cz` for
CZ of section 8 of specs/aggregate-proof-system.md, which is 19, or 21 at nu = 12. -/
def wholeRing (x : Circuit) := outerRows O x.dims x.S (verify77 O lb x) (Fold.fold O x.S x.cz)

/-- The form and the circuit of a system byte. A byte in pair i of `oneMessageBytes` gives `false` and circuit i of
`circuits`, and otherwise a byte in pair i of `ringBytes` gives `true` and circuit i. Any other byte gives `none`. -/
def circuitOf (byte : Nat) : Option (Bool × Circuit) :=
  let find (l : List (Nat × Nat)) := (l.zip circuits).find? fun y => y.1.1 = byte || y.1.2 = byte
  match find oneMessageBytes, find ringBytes with
  | some y, _ => some (false, y.2)
  | none, some y => some (true, y.2)
  | none, none => none

end Aggregate.Iop.Fidelity.All
