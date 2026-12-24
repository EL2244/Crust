import Aggregate.Circuit.Statement.Fidelity.Fold
import Aggregate.Unregistered.Statement.Fidelity.BoolTop
import Aggregate.Unregistered.Statement.Fidelity.LinkDefs
import Aggregate.Unregistered.Statement.Fidelity.OpenDefs
import Aggregate.Unregistered.Statement.Fidelity.OuterDefs
import Aggregate.Unregistered.Statement.Fidelity.PinsDefs
/-! # The outer circuit for unregistered keys

This module assembles the recorders of the parts of the inner verifier and of the fold of claims into one recording of
the outer circuit. It lists the five circuits and their ten system bytes, as in sections 1 and 6 of specs/unregistered-keys.md. The recorders are generic in the
type `R` of coefficients, with operations `O`, so they also
run on machine words. -/
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Opening

namespace Aggregate.Iop.Fidelity.All.Any

open Aggregate.Iop.Fidelity.Pins.Any

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R)

/-- The recorders of the parts of the inner verifier for the size class `c`: the draws and row checks of the arithmetic
table, the links, the Boolean half and the opening. The opening takes `own`, the words of the salt of the proof's
list, and the schedule `c.sched`. -/
def parts (own : Nat → Lc R) (c : Cls) : Top.Any.Parts R (Link.Any.Links R) (Out R) where
  draw := Rows.draw O c.rows.toShape
  r1 := Rows.Any.r1 O c.rows
  link := Link.Any.verify O c.n
  rows := Rows.Any.rows O c.rows
  pushLinks := Link.Any.pushLinks O c.n
  linkEval := Link.Any.linkEval O
  boolean := Any.boolean O lb (words O) c.n 10
  opening := Opening.Any.verify O own c.sched

/-- The parameters of one outer circuit. The field `c` is the size class of its inner proofs, and `k` is their count. The
field `payload` is the position of the first statement word after the accumulator, and `S` is the shape (MU, MR, 4) of
the stack of tables. -/
structure Circuit where
  c : Cls
  (k payload : Nat)
  S : Stack

/-- The dimensions that the recorder of the outer relation takes for the circuit `x`. The first two are zero. The others
are the count `x.k` of inner proofs, `x.c.coms`, the position `x.payload` and the prefix `x.c.descPre` of the
descriptor. -/
def Circuit.dims (x : Circuit) : Dims := ⟨0, 0, x.k, x.c.coms, x.payload, x.c.descPre⟩

/-- The value CZ, the count of free column coordinates of the accumulator's point. It is 21 if `x.c.n` exceeds 8, and 20
otherwise. -/
def Circuit.cz (x : Circuit) : Nat := if 8 < x.c.n then 21 else 20

/-- The five circuits, by size class and count of inner proofs: nu = 6 with one proof, nu = 8 with one and with four, nu =
10 with one and with four. Each `payload` is 36 + 4 NV with NV = MU + MR + 6. The stacks are those of the table in
section 6 of specs/unregistered-keys.md. -/
def circuits : List Circuit :=
  [⟨c6, 1, 216, 20, 19, 4⟩, ⟨c8, 1, 216, 20, 19, 4⟩, ⟨c8, 4, 232, 22, 21, 4⟩, ⟨c10, 1, 220, 21, 19, 4⟩,
    ⟨c10, 4, 232, 22, 21, 4⟩]

/-- The two system bytes of each circuit, small then fast, in the order of `circuits`. -/
def bytes : List (Nat × Nat) := [(109, 111), (13, 15), (29, 31), (141, 143), (169, 171)]

/-- The recorder of one inner verifier in the circuit `x`, on the digest words `digest`, the commitment `com` and the
count `cnt` of used slots. It takes the salt of the proof's list from `own`, with the empty linear combination past
its end, and the constant salt of the pair table from `ts`. It ignores its unnamed natural-number argument. -/
def verify (ts : List Nat) (x : Circuit) (_ : Nat) (own digest com : List (Lc R)) (cnt : Lc R) :=
  Top.Any.verify O (own.getD · []) (Any.tableSalt O ts) (x.c.top x.S) (parts O lb (own.getD · []) x.c) digest com cnt

/-- The recorder of the whole outer circuit `x`. It runs `Fidelity.Any.outerRows` on the dimensions `x.dims`, with
`verify` as the inner verifier and with the fold of claims on the stack `x.S` with `x.cz` free column coordinates. -/
def whole (ts : List Nat) (x : Circuit) := Any.outerRows O ts x.dims (verify O lb ts x) (Fold.fold O x.S x.cz)

/-- The circuit of a system byte: the first element of `circuits` whose pair in `bytes` holds `byte`. It is `none` for any
other byte. -/
def circuitOf (byte : Nat) : Option Circuit :=
  ((bytes.zip circuits).find? fun y => y.1.1 = byte || y.1.2 = byte).map (·.2)

/-- The recording for a system byte: the final state of `whole` on the circuit of that byte, run from the default state.
For a byte with no circuit it is the default state with the flag `bad` set. -/
def recording (ts : List Nat) (byte : Nat) : Sh R :=
  match circuitOf byte with
  | some x => (whole O lb ts x {}).2
  | none => { bad := true }

end Aggregate.Iop.Fidelity.All.Any
