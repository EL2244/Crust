import NistP.Models.P384Avx2.Digits
import NistP.Formulas.Shipped.LanesSlopeEnter
import NistP.Formulas.Shipped.LanesSlopeDouble
import NistP.Formulas.Shipped.LanesPairTables
import NistP.Formulas.Shipped.LanesColumnSum
import NistP.Formulas.Shipped.LanesHornerStart
import NistP.Formulas.Shipped.LanesHornerStep
import NistP.Formulas.Shipped.LanesHornerEnd
import NistP.Formulas.Shipped.LanesCombTree
import NistP.Formulas.Shipped.LanesCombHornerStart
import NistP.Formulas.Shipped.LanesCombHornerTurn
import NistP.Formulas.Shipped.LanesCombHornerLast

/-!
# P-384 on four lanes of double-precision floating point: the two cores on field elements
-/
namespace NistP.Models.P384Avx2
open NistP.Formulas NistP.Sched

variable {F : Type*} [CommRing F]

/-! ## `[k]P` -/

/-- The state `[H, K, S, eta]` after `i` doublings. -/
def plane (x y : F) (i : ℕ) : List F := lanes_slope_double.prog.eval^[i] (lanes_slope_enter.prog.eval [x, y])

/-- The four tables and their denominator, from the states `D i` after `i` doublings. -/
def tables (D : ℕ → List F) : List F :=
  lanes_pair_tables.prog.eval (D 0 ++ D 96 ++ D 192 ++ D 288 ++ D 48 ++ D 144 ++ D 240 ++ D 336)

/-- The entry `[x, ±y]` of the table of lane `j` for the four signs `d`. -/
def pick (T : List F) (j d : ℕ) : List F :=
  let y := T.getD (16 * j + 2 * place d + 1) 0
  [T.getD (16 * j + 2 * place d) 0, if 8 ≤ d then y else -y]

/-- Column `c`: `[x, 2 y, h, T]`. -/
def column (T : List F) (s c : ℕ) : List F :=
  lanes_column_sum.prog.eval
    (pick T 0 (digit s 0 c) ++ pick T 1 (digit s 1 c) ++ pick T 2 (digit s 2 c) ++ pick T 3 (digit s 3 c))

/-- The state `[a1, a2, P, K, X, Z, d, dd]` after `i` windows; `C` are the columns. It has `N = a1 - a2` and
`L = N K + P`; `d` is the denominator of the next column, `dd` its square. -/
def horner (C : ℕ → List F) (scale : F) : ℕ → List F
  | 0 => lanes_horner_start.prog.eval (C 23 ++ C 22 ++ [scale])
  | i + 1 => lanes_horner_step.prog.eval (horner C scale i ++ C (22 - i) ++ C (21 - i))

/-- `[4 X, ±4 N, 2 Z]`. -/
def finish (neg : Bool) (st : List F) (scale : F) : List F :=
  let r := lanes_horner_end.prog.eval (st ++ [scale])
  [4 * r.getD 0 0, if neg then -(4 * r.getD 1 0) else 4 * r.getD 1 0, 2 * r.getD 2 0]

/-- The routine `[k]P`. -/
def coreMul (k : ℕ) (x y : F) : List F :=
  let T := tables (plane x y)
  finish (negated k) (horner (column T (signs k)) (2 * T.getD 64 0) 23) (2 * T.getD 64 0)

/-! ## `[k]G` -/

/-- The entry `(x, ±y)` of table `m` for the signs of its teeth. -/
def look (tx ty : ℕ → ℕ → F) (s m : ℕ) (t : Sel) (l : List Sel) : F × F :=
  let i := index s (t.eval s) l
  (tx m i, if t.eval s then ty m i else -ty m i)

/-- `[x - x', x + x', y - y', y + y']`. -/
def record (a b : F × F) : List F := [a.1 - b.1, a.1 + b.1, a.2 - b.2, a.2 + b.2]

/-- The records of the points `e 0, .., e (2 m - 1)` in pairs. -/
def pairs (m : ℕ) (e : ℕ → F × F) : List F := (List.range m).flatMap fun i => record (e (2 * i)) (e (2 * i + 1))

def entry (tx ty : ℕ → ℕ → F) (s c t : ℕ) : F × F := look tx ty s t (top t c) (low t c)

/-- Lane `j`: `[x, 2 y, z]` of minus the sum of column `2 j` and twice column `2 j + 1` of the entries. -/
def tree (tx ty : ℕ → ℕ → F) (s j : ℕ) : List F :=
  lanes_comb_tree.prog.eval (pairs 4 (entry tx ty s (2 * j)) ++
    pairs 4 fun t => ((entry tx ty s (2 * j + 1) t).1, -(entry tx ty s (2 * j + 1) t).2))

/-- `[a1, a2, X Z, Z ^ 3]` from the four lanes. -/
def combHorner (B : ℕ → List F) : List F :=
  lanes_comb_horner_last.prog.eval (lanes_comb_horner_turn.prog.eval (lanes_comb_horner_turn.prog.eval
    (lanes_comb_horner_start.prog.eval (B 3) ++ B 2) ++ B 1) ++ B 0)

/-- `[2 X Z, a1 - a2, 2 Z ^ 3]`. -/
def finishBase (r : List F) : List F := [2 * r.getD 2 0, r.getD 0 0 - r.getD 1 0, 2 * r.getD 3 0]

/-- The routine `[k]G`; the tables hold multiples of `-G / 2`. -/
def coreBase (tx ty : ℕ → ℕ → F) (k : ℕ) : List F := finishBase (combHorner (tree tx ty (k + offset)))

end NistP.Models.P384Avx2
