import Rust.SeedEnginePlan.Funs
import Refine.SeedEngine.Statement.ShortRing
/-! # Sides and dots

The paragraph on dots in section 10 of specs/seed-engine.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

/-- A cap on all counts and lengths. -/
def cap : ℕ := 2 ^ 32

/-- The number of entry (i, b) of a side among count entries, if there is one. -/
def entryOf (v : View) (count i b : ℕ) : Option ℕ :=
  let e : ℤ := v.start.val + i * v.row.val + b * v.step.val
  if 0 ≤ e ∧ e < count then some e.toNat else none
/-- Lane o of entry (i, b) of a side on the lanes x, with n lanes to an entry, or zero. -/
def sideLane {R : Type} [Zero R] (x : List R) (v : View) (n i b o : ℕ) : R :=
  (entryOf v (x.length / n) i b).elim 0 fun e => x.getD (e * n + o) 0
/-- The count rows of a side in turn, each with its terms in turn. -/
def laid {R : Type} [Zero R] (x : List R) (v : View) (count inner n : ℕ) : List R :=
  (List.range (count * inner * n)).map fun t => sideLane x v n (t / n / inner) (t / n % inner) (t % n)
/-- Lane o of row r and column c of a dot, on the lanes x of its left wire and y of its right wire. -/
def dotLane {R : Type} [CommRing R] (d : Dot) (x y : List R) (r c o : ℕ) : R :=
  ∑ b ∈ Finset.range d.inner.val, sideLane x d.left d.outer.val r b o * sideLane y d.right d.outer.val c b o
/-- All lanes of a dot, with that of (r, c, o) at (r cols + c) outer + o. -/
def dotLanes {R : Type} [CommRing R] (d : Dot) (x y : List R) : List R :=
  (List.range (d.rows.val * d.cols.val * d.outer.val)).map fun l =>
    dotLane d x y (l / d.outer.val / d.cols.val) (l / d.outer.val % d.cols.val) (l % d.outer.val)

/-- The ranges of distances and sizes. -/
def ViewOk (v : View) : Prop := |v.start.val| ≤ 2 ^ 20 ∧ |v.row.val| ≤ 2 ^ 20 ∧ |v.step.val| ≤ 2 ^ 20
def Size (n : Usize) : Prop := 1 ≤ n.val ∧ n.val ≤ 2 ^ 20
structure DotOk (d : Dot) : Prop where
  left : ViewOk d.left
  right : ViewOk d.right
  sizes : Size d.outer ∧ Size d.rows ∧ Size d.cols ∧ Size d.inner
  lanes : d.rows.val * d.cols.val * d.outer.val < cap
/-- The sides change places, with rows and columns, if the rows are more than the columns and fit a group of g lanes. -/
def Swaps (d : Dot) (g : ℕ) : Prop := d.cols.val < d.rows.val ∧ d.rows.val ≤ g
def swapped (d : Dot) : Dot := { d with left := d.right, right := d.left, rows := d.cols, cols := d.rows }

end Refine.SeedEngine.Batch
