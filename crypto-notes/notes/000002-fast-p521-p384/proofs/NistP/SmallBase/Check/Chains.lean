import NistP.SmallBase.Check.Windows
/-! # One point by tables of odd multiples and a chain of doublings (windows.c), on lists -/
namespace NistP.SmallBase

/-- An instruction on the room: product 11, square 13, sum 14, difference 15 or copy 17 of n neighbours.  The places 254 and 255 hold 0 and 1. -/
structure Move where
  (code n d a b : Nat)
  deriving Repr, Inhabited

/-- The room has x and n of a column at 6 and 7, a second part of the top column at 8 and 9, F² at 10, and results from 12 on. -/
structure Chain where
  (tables teeth : Nat)
  (fx fn : Int)      -- the factors of x and n in the columns but the lowest
  (turns last : Nat)      -- doublings in a window, and before leave
  (parts selected : Bool)
  room : Nat
  (enter twice seam leave : List Move)
  deriving Inhabited

namespace Chain
variable (h : Chain) (bits : Nat)
def columns : Nat := (bits + h.tables * h.teeth - 1) / (h.tables * h.teeth)
def width : Nat := if h.tables = 2 then 2 * h.teeth else h.teeth
def gap : Nat := if h.tables = 4 then h.teeth * h.columns bits else h.teeth
/-- The lowest place of the digit of table m in column j -/
def place (m j : Nat) : Nat := h.gap bits * m + h.width * j
/-- Table and entry of the 32 points that tables gives, for two or four tables -/
def places : List (Nat × Nat) := (List.range 32).map fun k => (k % h.tables, 32 / h.tables - 1 - k / h.tables)
end Chain

namespace Ops
variable {α : Type} (A : Ops α)

def fetch (r : List α) (i : Nat) : α := if i = 255 then A.one else r.getD i A.zero
def move (r : List α) (s : Move) : List α :=
  let v := (List.range s.n).map fun j =>
    let a := A.fetch r (s.a + j)
    let b := A.fetch r (s.b + j)
    if s.code = 11 then A.mul a b else if s.code = 13 then A.mul a a else if s.code = 14 then A.add a b else if s.code = 15 then A.sub a b else a
  v.zipIdx.foldl (fun r x => r.set (s.d + x.2) x.1) r
def play (l : List Move) (r : List α) : List α := l.foldl A.move r
def plays (l : List Move) : Nat → List α → List α
  | 0, r => r
  | k + 1, r => A.play l (plays l k r)
def give (r : List α) (t : α × α) : List α := (r.set 6 t.1).set 7 t.2

def many (a : α) : Nat → α
  | 0 => A.zero
  | k + 1 => A.add (many a k) a
def by' (k : Int) (a : α) : α := if k < 0 then A.sub A.zero (A.many a k.natAbs) else A.many a k.natAbs
def stored (h : Chain) (t : α × α) : α × α := (A.by' h.fx t.1, A.by' h.fn t.2)

/-- The room at the start, for the top column t, its second part u and F² -/
def opening (h : Chain) (t u : α × α) (ff : α) : List α :=
  A.play h.enter ((((give (.replicate h.room A.zero) (A.stored h t)).set 8 u.1).set 9 u.2).set 10 ff)
/-- A window that adds the column t -/
def window (h : Chain) (r : List α) (t : α × α) : List α := A.play h.seam (give (A.plays h.twice h.turns r) (A.stored h t))
/-- The end, with the lowest column t: the four results -/
def closing (h : Chain) (r : List α) (t : α × α) : (α × α) × (α × α) :=
  let r := A.play h.leave (give (A.plays h.twice h.last r) t)
  ((A.fetch r 12, A.fetch r 13), A.fetch r 14, A.fetch r 15)

/-- The c columns over one F, the second part of the top one, and F², from rows of c points over the F of scale -/
def columnsOf (h : Chain) (c : Nat) (ps : List (α × α)) (scale : α × α) : List (α × α) × (α × α) × α :=
  if h.tables = 2 then
    let k := c - h.parts.toNat
    let r := A.adds false ((ps.take k).zip ((ps.drop c).take k)) ((if h.parts then [A.nth ps (c - 1), A.nth ps (2 * c - 1)] else []) ++ [scale])
    (r.1 ++ r.2.1.take h.parts.toNat, if h.parts then A.nth r.2.1 1 else (A.zero, A.zero), (A.nth r.2.1 (2 * h.parts.toNat)).1)
  else if h.tables = 4 then
    let r := A.merge ((List.range c).map fun j =>
      let l := A.adds false [(A.nth ps j, A.nth ps (2 * c + j)), (A.nth ps (c + j), A.nth ps (3 * c + j))] []
      ((A.nth l.1 0, A.nth l.1 1), l.2.2))
    (r.1, (A.zero, A.zero), A.mul scale.1 r.2.1)
  else (ps, (A.zero, A.zero), scale.1)

/-- window_sum: X and the square of its denominator.  A chain that selects takes its first pair of results if s = n, and the second if s = −n. -/
def windowSum (h : Chain) (c : Nat) (ps : List (α × α)) (scale : α × α) (s n : α) : α × α :=
  let t := A.columnsOf h c ps scale
  let r := A.closing h (((t.1.take (c - 1)).tail.reverse).foldl (A.window h) (A.opening h (A.nth t.1 (c - 1)) t.2.1 t.2.2)) (A.nth t.1 0)
  let pick (a b : α) := A.add (A.mul (A.add a b) n) (A.mul (A.sub a b) s)
  let q := if h.selected then (pick r.1.1 r.2.1, pick r.1.2 r.2.2) else let j := A.chainUp true r.1 r.2 [A.nth t.1 0]; (j.1.1, j.2.1)
  (q.1, A.mul q.2 t.2.2)

/-- The states after so many more doublings each -/
def along : List Nat → Plane α → List (Plane α)
  | [], _ => []
  | k :: l, p => A.doubles k p :: along l (A.doubles k p)
/-- grow for g tables side by side: the points, and the rows with what stands behind them -/
def spreadBy (g : Nat) : Nat → List (α × α) × List (α × α) → List (α × α) × List (α × α)
  | 0, st => st
  | k + 1, st => let r := A.adds true (st.1.zipIdx.map fun x => (x.1, A.nth st.2 (x.2 % g))) (st.2.drop g); spreadBy g k (r.1, r.2.1)
/-- window_tables for two or four tables, with the random scale f in the denominator: the 32 points, and (F², F³) -/
def windowTables (h : Chain) (bits : Nat) (p : Plane α) (f : α) : List (α × α) × (α × α) :=
  let all := h.tables * h.teeth
  let st := A.along ((List.range all).map fun i => if i = 0 then 0 else if i % h.teeth = 0 then h.gap bits - h.teeth + 1 else 1) p
  let c := A.common3 ((List.range all).map (fun q => A.exit3 (st.getD (q % h.tables * h.teeth + q / h.tables) p)) ++ [((A.zero, A.zero), f)])
  let r := A.spreadBy h.tables (h.teeth - 1) ((c.1.take all).drop (all - h.tables), c.1.take (all - h.tables) ++ [c.2])
  (r.1, A.nth r.2 0)

end Ops
end NistP.SmallBase
