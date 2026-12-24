import Aggregate.Circuit.Statement.Slot
/-! # A message for each slot: definitions

This module prepares the slot circuit for a message in each slot of an inner proof.
It defines the 27
public positions `pub` at which message words enter the slot circuit as constants, and the shared circuit `eachCirc`, whose
constants at these positions are zero (section 2 of specs/aggregate-inner-proof.md). It also defines
the map `remap` on a circuit's constants and the condition `Apart` on the entries of a stack of
tables. The function `mstarAt` is the extension Tab of the
tables (section 6 of specs/aggregate-proof-system.md). The module states
no claim. -/

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot.Each

open Aggregate.Circuit.Rounds.Circ

/-- The 27 public positions of the slot circuit, in the order of the message words `W_0` to `W_26`. The first 26 are pairs
(unit, lane): inputs 8 to 16 of unit 0, then inputs 0 to 16 of unit 1. The last is (10, 2), expression `c1` of generic
row 0, since generic rows are numbered after the ten units. -/
def pub : List (ℕ × ℕ) := (List.range 26).map (fun i => ((8 + i) / 17, (8 + i) % 17)) ++ [(10, 2)]

/-- The circuit `c` with the constant `k` of each expression at position `p` replaced by `f p k`, and each round constant
`x` replaced by `g x`. Input `l` of unit `k` has position (k, l). Generic row `k` has positions (n + k, 0) to (n + k,
5) for `a1`, `b1`, `c1`, `a2`, `b2`, `c2`, where n is the number of units. -/
def remap (c : CCirc) (f : ℕ × ℕ → W → W) (g : W → W) : CCirc :=
  let put := fun (p : ℕ × ℕ) (e : WordExpr) => (⟨e.terms, f p e.konst⟩ : WordExpr)
  let n := c.units.length
  ⟨c.tl, c.units.mapIdx fun k u => ⟨u.t0, u.rc.map g, fun l => put (k, l) (u.input l)⟩,
    c.genRows.mapIdx fun k r => ⟨put (n + k, 0) r.a1, put (n + k, 1) r.b1, put (n + k, 2) r.c1,
      put (n + k, 3) r.a2, put (n + k, 4) r.b2, put (n + k, 5) r.c2⟩⟩

/-- The shared slot circuit: the circuit that `slotCirc` builds for the empty message, with the constant at each public
position in `pub` set to zero. Each slot later adds its own message word at these positions. -/
def eachCirc : CCirc := remap (slotCirc []) (fun p k => if p ∈ pub then 0 else k) id

section Tables
variable {F : Type} [CommRing F]

/-- A bit as an element of the ring `F`: 1 for `true` and 0 for `false`. -/
def el (b : Bool) : F := if b then 1 else 0

/-- The weight eq(x, j) on the first `n` coordinates: the product over i < `n` of `x i` if bit i of `j` is set, and of 1 -
`x i` otherwise. It reads only the low `n` bits of `j`. In characteristic 2, 1 - `x i` is the specification's 1 + x_i. -/
def eqN (n : ℕ) (x : ℕ → F) (j : ℕ) : F := ∏ i ∈ Finset.range n, if j.testBit i then x i else 1 - x i

/-- The multilinear extension of the table `f` of 2^`n` entries at the point `x`. It is the sum over j < 2^`n` of `eqN n x
j` times `f j`. -/
def ext (n : ℕ) (f : ℕ → F) (x : ℕ → F) : F := ∑ j ∈ Finset.range (2 ^ n), eqN n x j * f j

/-- `crOf i` is the expression kind of message word `i` among the 27. It is 1, a lane of a unit, for `i < 26`, and 0, an
expression of a generic row, for word 26. -/
def crOf (i : ℕ) : ℕ := if i < 26 then 1 else 0
/-- `idxOf i` is the expression index of message word `i` among the 27, read with `crOf i`. Words 0 to 8 go to `8 + i`,
lanes 8 to 16 of unit 0, and words 9 to 25 go to `23 + i`, lanes 0 to 16 of unit 1. Word 26 goes to 2, the expression
`c1` of generic row 0. -/
def idxOf (i : ℕ) : ℕ := if i < 9 then 8 + i else if i < 26 then 23 + i else 2

/-- A point of a stack of tables, as in section 6 of specs/aggregate-proof-system.md. The fields `col`, `row`, `sel` and
`ty` hold the coordinates for the column, the row, the matrix and the table. Each field maps an index i to coordinate
i, and the type fixes no count of coordinates. -/
structure Point (F : Type) where
  (col row sel ty : ℕ → F)
/-- One entry of a stack of tables. The fields `ty`, `sel`, `row` and `col` hold the numbers of its table, matrix, row and
column. The field `val` holds its value. -/
structure Entry (F : Type) where
  (ty sel row col : ℕ)
  val : F

/-- The weight at the point `P` of the place in table `ty`, matrix `s`, row `row` and column `col`. It is the product of
four values of `eqN`, on 4 table, 2 matrix, `M` row and `MU` column coordinates. Here `M` is the specification's MR. -/
def weigh (MU M : ℕ) (P : Point F) (ty s row col : ℕ) : F :=
  eqN 4 P.ty ty * eqN 2 P.sel s * eqN M P.row row * eqN MU P.col col

/-- The extension Tab of the tables at the point `P`, for the list of entries `E` (section 6 of specs/aggregate-proof-system.md). It sums over `E` the weight
`weigh` of each entry's place times the entry's value. -/
def mstarAt (MU M : ℕ) (E : List (Entry F)) (P : Point F) : F :=
  (E.map fun e => weigh MU M P e.ty e.sel e.row e.col * e.val).sum

end Tables

/-- A condition on the entries `E` of a stack. Each entry has a table number below 16, and each entry of table 14 lies in
a column from 2^(`ln` + 2) on and below 2^`MU`. So the entries of table 14 lie above the columns of the message tables
(section 8 of specs/aggregate-proof-system.md). -/
def Apart {F : Type} (MU ln : ℕ) (E : List (Entry F)) : Prop :=
  ∀ e ∈ E, e.ty < 16 ∧ (e.ty = 14 → 2 ^ (ln + 2) ≤ e.col ∧ e.col < 2 ^ MU)

end Aggregate.Circuit.Rounds.Circ.Slot.Each
