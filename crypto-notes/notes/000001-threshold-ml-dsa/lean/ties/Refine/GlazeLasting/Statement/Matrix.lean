import Rust.GlazeLastingMatrix.Funs
import Refine.GlazeLasting.Statement.Arith
import Refine.MoulinUnaided.Statement.Boxes
/-! # The matrix G of the early test, and K2 (section 2 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical Finset
open Glaze (Flow Runs firstKept draws)
open MoulinUnaided.Wire (Coin calls coinOf)

namespace Matrix
/-- The numbers c_0 to c_733 are those of the code's table. Tabled compares them with the masses of the Gaussian. -/
def table : List ℕ := nats matrix.sizes.SIZES.val
/-- The entry that a word gives. -/
def entry (x : ℕ) : Option ℤ :=
  let s : ℤ := table.findIdx (x / 2 < ·); if x / 2 < table[733]! then some (if x % 2 = 1 then -s else s) else none
def drawn (f : Flow) (n : ℕ) : Option (List ℤ) := (draws (firstKept 4 (fun b => entry (number b)) f) n 0).map (·.1)
/-- Row r reads the stream (0, r) of the toss. -/
def read [Ext] (t : Coin) (n : ℕ) : Option (List (List ℤ)) := (List.range 48).mapM fun r => drawn (t.stream calls 0 r) n

abbrev Square := ℕ → ℕ → ℤ
def inner (x y : List ℤ) : ℤ := ∑ c ∈ range x.length, x[c]! * y[c]!
/-- A = 2^40 (6 2^28 I - 5 G G^T). -/
def shifted (G : List (List ℤ)) : Square := fun i j => 2 ^ 40 * ((if i = j then 6 * 2 ^ 28 else 0) - 5 * inner G[i]! G[j]!)
/-- The factor L gains column j, if the pivot is positive and no entry passes 2^36. -/
def column (A L : Square) (j : ℕ) : Option Square :=
  let d := A j j - 2 ^ 42 - ∑ k ∈ range j, L j k ^ 2
  let root : ℤ := d.toNat.sqrt
  let e (i : ℕ) := (A i j - ∑ k ∈ range j, L i k * L j k).tdiv root
  if 0 < d ∧ ∀ i ∈ Ioo j 48, |e i| ≤ 2 ^ 36 then some fun i k => if k = j ∧ j ≤ i ∧ i < 48 then (if i = j then root else e i) else L i k else none
/-- K2: the factor exists, and each diagonal entry of A - L L^T is at least the sum of the sizes of the others in its row. -/
def Short (G : List (List ℤ)) : Prop := ∃ L ∈ (List.range 48).foldlM (column (shifted G)) 0,
  let R (i j : ℕ) := shifted G i j - ∑ k ∈ range 48, L i k * L j k
  ∀ i < 48, ∑ j ∈ (range 48).erase i, |R i j| ≤ R i i
/-- G v over the integers, and G^T chi modulo Q. -/
def times (G : List (List ℤ)) (v : List ℤ) : List ℤ := G.map (inner · v)
def back (G : List (List ℤ)) (n : ℕ) (chi : List ZQ) : List ZQ := (List.range n).map fun c => ∑ r ∈ range 48, (((G[r]!)[c]! : ℤ) : ZQ) * chi[r]!

/-- The matrix holds 48 rows of n entries of size 733 at most. -/
structure Is (m : matrix.Matrix) (n : ℕ) (G : List (List ℤ)) : Prop where
  (size : m.n.val = n ∧ n ≤ 16384) (rows : G.length = 48 ∧ ∀ x ∈ G, x.length = n ∧ ∀ a ∈ x, |a| ≤ 733)
  (data : m.g.val.map (·.val) = G.flatten)

class Laws : Prop where
  short : ∀ {m n G}, Is m n G → m.short ⦃ b => b = true ↔ Short G ⦄
  times : ∀ {m n G} (v : Slice I64), Is m n G → v.length = n → (∀ a ∈ v.val, |a.val| < 2 ^ 60) →
    m.times v ⦃ r => r.val.map (·.val) = times G (v.val.map (·.val)) ∧ ∀ a ∈ r.val, |a.val| < 2 ^ 84 ⦄
  back : ∀ {m n G chi} (x : Slice zq.Zq), Is m n G → AreZ x.val chi → chi.length = 48 → m.back x ⦃ r => AreZ r.val (back G n chi) ⦄
class Drawn [Ext] : Prop where
  read : ∀ t (n : Usize), n.val ≤ 16384 → Runs (matrix.Matrix.read t n) (read (coinOf t) n.val) fun m G => Is m n.val G

/-- **K2 and the two products are those of the text**, on the laws of residues. -/
def Claim : Prop := ∀ [Arith.Laws], Laws
/-- **The matrix is that of the toss**, and the call runs without end just where a row does. -/
def Reads : Prop := ∀ [Ext], Drawn
/-- **K2 bounds the matrix**: no vector x of 48 real numbers has |G^T x|^2 above 1.2 2^28 |x|^2. -/
def Bounds : Prop := ∀ (G : List (List ℤ)) (n : ℕ), (∀ i < 48, G[i]!.length = n) → Short G → ∀ x : ℕ → ℝ,
  5 * ∑ c ∈ range n, (∑ r ∈ range 48, (((G[r]!)[c]! : ℤ) : ℝ) * x r) ^ 2 ≤ 6 * 2 ^ 28 * ∑ r ∈ range 48, x r ^ 2
/-- The mass of s under the Gaussian of deviation 128 on the integers. -/
def mass (s : ℕ) : ℝ := Real.exp (-(s : ℝ) ^ 2 / (2 * 128 ^ 2)) / ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * 128 ^ 2))
/-- **The table is that of its Gaussian.** -/
def Tabled : Prop := table.length = 734 ∧ table[0]! = ⌊2 ^ 31 * mass 0⌋₊ ∧ ∀ s < 733, table[s + 1]! = table[s]! + ⌊2 ^ 32 * mass (s + 1)⌋₊
end Matrix
end Refine.GlazeLasting
