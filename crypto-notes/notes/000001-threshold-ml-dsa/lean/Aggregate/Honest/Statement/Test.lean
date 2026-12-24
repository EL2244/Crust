import Aggregate.Honest.Statement.MessageValue
import Aggregate.Honest.Statement.Permutation
open Aggregate.Honest.Permutation

/-!
# Tests on a table and on the accumulated claim

The table holds the circuit's words in the order in which they are committed, up to the last committed word. The first test
reads the matrices from the list of terms and checks rows, calls of the permutation and the statement. The second checks
the accumulated claim. This file imports no library, so that the test can be compiled.
-/

namespace Aggregate.Honest.Run
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Honest.Value

variable (ly : Lay) (W : Array UInt64)

/-- The word in column y of the matrices. The matrices count the 64 words of an instance first, and the table counts 2^lu
instances first. -/
def cell (y : Nat) : UInt64 := W.getD (y / 64 % 2 ^ ly.lu + 2 ^ ly.lu * (y % 64 + 64 * (y / 64 / 2 ^ ly.lu))) 0

/-- Row x of matrix j, times the table. -/
def row (T : Table Q) (j x : Nat) : Q := (T.getD (4 * x + j) []).foldr (fun t s => t.2.k (cell ly W t.1) + s) 0

/-- All columns lie below 2^mu, and the products, the linear rows and the groups of sixteen products hold. -/
def rows (T : Table Q) : Bool :=
  T.all (·.all (·.1 < 2 ^ ly.mu)) &&
  (List.range (2 ^ (ly.mi + 5))).all (fun x => (x.testBit 4 || row ly W T 0 x * row ly W T 1 x == row ly W T 2 x) &&
    row ly W T 3 x == 0) &&
  (List.range (2 ^ ly.mi)).all fun h =>
    ((List.range 16).map fun l => row ly W T 0 (l + 16 + 32 * h) * row ly W T 1 (l + 16 + 32 * h)).sum ==
      ((List.range 16).map fun l => row ly W T 2 (l + 16 + 32 * h)).sum

/-- Instance n holds a call of the permutation of twelve rounds: its input with zero in lane 16, the state after six rounds,
and 15 lanes of its output. -/
def call (n : Nat) : Bool :=
  let w (c : Nat) := (cell ly W (c + 64 * n)).toBitVec
  let a := run 0 (keep fun x y => let l := x.val + 5 * y.val; if l < 16 then w l else if 17 ≤ l then w (l - 1) else 0) 6
  let o := run 1 a 6
  (List.range 25).all fun l => a.getD l 0 == w (24 + l) && (7 ≤ l || o.getD l 0 == w (49 + l)) &&
    (l < 17 || o.getD l 0 == w (39 + l))

/-- Instance n holds eight ANDs of words. -/
def ands (n : Nat) : Bool :=
  (List.range 8).all fun y => cell ly W (16 + y + 64 * n) == cell ly W (y + 64 * n) &&& cell ly W (8 + y + 64 * n)

/-- The terms of type ty alone, as a list of type 0. -/
def only (L : Terms) (ty : Nat) : Terms := { L with terms := (L.terms.filter (·.ty = ty)).map ({ · with ty := 0 }) }

/-- The layout has the form that the test reads. The table has at most 2^mu - cut words, ends with the statement, and meets
the rows of type ty, the calls and the ANDs. -/
def witness (L : Terms) (ty : Nat) (st : List UInt64) : Bool :=
  let top := 2 ^ ly.mu - ly.cut
  ly.nn == 0 && ly.lu + 6 ≤ ly.mu && ly.cut % (64 * 2 ^ ly.lu) == 0 && W.size ≤ top &&
    (List.range (2 ^ ly.sl)).all (fun i => cell ly W (top - 2 ^ ly.sl + i) == st.getD i 0) &&
    rows ly W (table valQ (only L ty) (ly.mi + 5)) && (List.range (2 ^ ly.lu * ly.nb)).all (call ly W) &&
    (List.range (2 ^ ly.lu * ly.na)).all fun n => ands ly W (n + 2 ^ ly.lu * ly.nb)

/-- The table of messages at the point P, where word i of row j of inner proof c is tab c j i. It has type 14 of 16, rows
of 27 words and room for four inner proofs. -/
def messages (MU M ln k : Nat) (tab : Nat → Nat → Nat → BitVec 64) (P : Nat → Q) : Q :=
  let ty := (eqTable (from' (MU + M + 2) P) 4).getD 14 0
  let w := bitWeights MU M P
  let col := eqTable P (ln + 2)
  let high := (List.range (MU - (ln + 2))).foldr (fun k z => z * (1 + P (ln + 2 + k))) 1
  ((List.range k).map fun c => ((List.range (2 ^ ln)).map fun j =>
    ty * (col.getD (c + 4 * j) 0 * high) * ((List.range 27).map fun i =>
      (((List.range 64).filter fun b => (tab c j i).getLsbD b).map fun b => w.getD (64 * i + b) 0).sum).sum).sum).sum

/-- The accumulated claim in the statement is true of the fixed tables and the messages. -/
def claim (L : Terms) (ln k : Nat) (tab : Nat → Nat → Nat → BitVec 64) (st : List UInt64) : Bool :=
  let nv := ly.MU + ly.M + 6
  let el (i : Nat) : Q := ⟨st.getD (32 + 4 * i) 0, st.getD (32 + 4 * i + 1) 0, st.getD (32 + 4 * i + 2) 0, st.getD (32 + 4 * i + 3) 0⟩
  let P := ((List.range nv).map fun k => el (nv - 1 - k)).toArray
  let p (k : Nat) := P.getD k (el 0)
  L.stack == (ly.MU, ly.M, ly.lty) && eval valQ L p + messages ly.MU ly.M ln k tab p == el nv

end Aggregate.Honest.Run
