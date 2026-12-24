import Aggregate.Circuit.Statement.Fidelity.Lists
/-! # Checking tables 8 to 14 of a system's term list

This module tests the entries of a system's term list at tables 8 to 14 (section 6 of specs/aggregate-proof-system.md). For each of the inner proof's six fixed
tables, it places the entries by row and matrix and compares
them with a table of wanted columns (section 10 of specs/aggregate-inner-proof.md). It transposes table 10, the
wiring gamma, before this comparison. It also checks that table 14 has all its entries in the column where the
statement starts, above the columns of the message tables (section 8 of specs/aggregate-proof-system.md). -/

namespace Aggregate.Iop.Fidelity.Stack

open Aggregate.Iop.Fidelity.Tie

/-- A table of wanted columns. Place `4 x + sel` lists the columns at which row `x` of matrix `sel` holds a one. A column
listed twice cancels, as in a sum over a binary field. -/
abbrev Want := Array (List Nat)

/-- The table of wanted columns for 2^18 rows, with four matrices each. Place `p` holds `f p`. -/
def cache (f : Nat → List Nat) : Want := (Array.range (4 * 2 ^ 18)).map f

/-- Transposes an entry. The result has matrix 0, its row is the entry's column, and its column is the entry's place `4
row + sel`. The value stays the same. -/
def turn (e : Entry Q) : Entry Q := ⟨0, e.col, 4 * e.row + e.sel, e.e⟩

/-- The test requires every entry of `es` to have `sel` < 4 and `row` < 2^18. At each of the 4 x 2^18 places 4 row + sel,
the entries must sum, column by column, to one at the columns that `w` lists an odd number of times and to zero at all
others. A place beyond the end of `w` lists no column. -/
def rowsAre (es : List (Entry Q)) (w : Want) : Bool :=
  let T := es.foldl put (Array.replicate (4 * 2 ^ 18) [])
  es.all (fun e => e.sel < 4 && e.row < 2 ^ 18) &&
    (List.range (4 * 2 ^ 18)).all fun p => same 0 (T.getD p []) ((w.getD p []).map fun y => (y, 1))

/-- The test runs `rowsAre` on the entries of table `ty` of `L` against element `ty` - 8 of `W`, or against the empty
table if `W` has no such element. For table 10, which holds the wiring gamma, it first applies `turn` to each entry
and so compares by columns. -/
def codeOk (L : Terms) (W : List Want) (ty : Nat) : Bool :=
  rowsAre (if ty = 10 then (L.entries valQ ty).map turn else L.entries valQ ty) (W.getD (ty - 8) #[])

/-- Tests table 14. Let `y = 2^mu - cut - 2^sl` be the column where the statement starts. The test requires `mu <= MU`,
requires `2^(ln + 2) <= y`, and requires every entry of table 14 to lie in column `y`. -/
def unusedOk (L : Terms) (ly : Lay) (ln : Nat) : Bool :=
  let y := 2 ^ ly.mu - ly.cut - 2 ^ ly.sl
  ly.mu ≤ ly.MU && 2 ^ (ln + 2) ≤ y && (L.entries valQ 14).all fun e => e.col = y

/-- The test checks a term list `L` for the layout `ly`, inner proofs of 2^`ln` slots and `cz` free column coordinates. It
requires `L.stack` to equal (`ly.MU`, `ly.M`, 4), with `cz` <= `ly.MU` and 18 <= `ly.M`. It also requires that tables
8 to 13 pass `codeOk` against `W` and that table 14 passes `unusedOk`. -/
def listOk (W : List Want) (ly : Lay) (ln cz : Nat) (L : Terms) : Bool :=
  L.stack = (ly.MU, ly.M, 4) && cz ≤ ly.MU && 18 ≤ ly.M &&
    [8, 9, 10, 11, 12, 13].all (codeOk L W) && unusedOk L ly ln

end Aggregate.Iop.Fidelity.Stack
