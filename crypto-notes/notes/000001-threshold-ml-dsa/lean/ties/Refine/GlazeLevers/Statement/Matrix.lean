import Refine.GlazeLevers.Statement.Class
import Refine.GlazeLasting.Statement.Matrix
/-! # The matrix G of a class, and K2 (section 2 of specs/glaze-lasting-levers.md)

Words and entries are read as in Refine.GlazeLasting, on the same table, which Matrix.Tabled compares there with its Gaussian. The seed is any string of
64 bytes. SHAKE256 is an outside call of moulin-core with no law. -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical Finset
open Common (Bytes)
open Glaze (Flow Runs cshake digest)
open GlazeLasting (ZQ AreZ)
open GlazeLasting.Matrix (drawn inner Square times)

/-- The number of a class, its rows, the number f, the cap on slots, and whether G comes from a hash. -/
structure Sizes where
  (number rows f cap : ℕ) (hashed : Bool)
def sizes (c : class.Class) : Sizes := ⟨(kind c).number, (kind c).rows, (kind c).f, (kind c).slots, 4 ≤ (kind c).number⟩
def source [X : moulin_core.Ext] (k : Sizes) (seed : Bytes) (r : ℕ) : Flow :=
  X.shake256 (digest cshake (if k.hashed then "glaze-levers/hashed-matrix" else "glaze-levers/tossed-matrix") [seed, le 1 k.number ++ le 1 r])
/-- Streams are read four at a time, so up to three rows past the last one are drawn and dropped. -/
def read [moulin_core.Ext] (k : Sizes) (seed : Bytes) (n : ℕ) : Option (List (List ℤ)) :=
  ((List.range (4 * ((k.rows + 3) / 4))).mapM fun r => drawn (source k seed r) n).map (·.take k.rows)
/-- A = 2^40 (2^14 f cap I - 20 G G^T). -/
def scaled (k : Sizes) (G : List (List ℤ)) : Square := fun i j => 2 ^ 40 * ((if i = j then 2 ^ 14 * (k.f : ℤ) * k.cap else 0) - 20 * inner G[i]! G[j]!)
/-- The factor L of m rows gains column j, or fails on a pivot or a size. -/
def column (m : ℕ) (A L : Square) (j : ℕ) : Option Square :=
  let d := A j j - 2 ^ 45 - ∑ k ∈ range j, L j k ^ 2
  let root : ℤ := d.toNat.sqrt
  let e (i : ℕ) := (A i j - ∑ k ∈ range j, L i k * L j k).tdiv root
  if 0 < d ∧ ∀ i ∈ Ioo j m, |e i| ≤ 2 ^ 38 then some fun i k => if k = j ∧ j ≤ i ∧ i < m then (if i = j then root else e i) else L i k else none
/-- Each diagonal entry of A - L L^T is at least the sum of the sizes of the others in its row. -/
def Dominant (m : ℕ) (A L : Square) : Prop :=
  let R (i j : ℕ) := A i j - ∑ k ∈ range m, L i k * L j k
  ∀ i < m, ∑ j ∈ (range m).erase i, |R i j| ≤ R i i
/-- K2: the factor exists, and its rest is dominant. -/
def Short (k : Sizes) (G : List (List ℤ)) : Prop := ∃ L ∈ (List.range k.rows).foldlM (column k.rows (scaled k G)) 0, Dominant k.rows (scaled k G) L
/-- G^T chi modulo Q. -/
def back (G : List (List ℤ)) (n : ℕ) (chi : List ZQ) : List ZQ :=
  (List.range n).map fun c => ∑ r ∈ range G.length, (((G[r]!)[c]! : ℤ) : ZQ) * chi[r]!

/-- The matrix holds the rows of its class, each with n entries of size 733 at most. -/
structure Is (m : matrix.Matrix) (c : class.Class) (n : ℕ) (G : List (List ℤ)) : Prop where
  (size : m.class = c ∧ m.rows.val = (sizes c).rows ∧ m.n.val = n ∧ n ≤ 65536)
  (rows : G.length = (sizes c).rows ∧ ∀ x ∈ G, x.length = n ∧ ∀ a ∈ x, |a| ≤ 733) (data : m.g.val.map (·.val) = G.flatten)

class Laws [Ext] : Prop where
  read : ∀ c (seed : Std.Array U8 64#usize) (n : Usize), n.val ≤ 65536 →
    Runs (matrix.Matrix.read c seed n) (read (sizes c) (bytes seed.val) n.val) fun m G => Is m c n.val G
  line : ∀ {m c n G} (r : Usize), Is m c n G → r.val < G.length → m.row r ⦃ s => s.val.map (·.val) = G[r.val]! ⦄
  short : ∀ {m c n G}, Is m c n G → m.short ⦃ b => b = true ↔ Short (sizes c) G ⦄
  times : ∀ {m c n G} (v : Slice I64), Is m c n G → v.length = n → (∀ a ∈ v.val, |a.val| < 2 ^ 60) →
    m.times v ⦃ r => r.val.map (·.val) = times G (v.val.map (·.val)) ∧ ∀ a ∈ r.val, |a.val| < 2 ^ 86 ⦄
  back : ∀ {m c n G chi} (x : Slice glaze_lasting.zq.Zq), Is m c n G → AreZ x.val chi → chi.length = G.length →
    m.back x ⦃ r => AreZ r.val (back G n chi) ⦄

/-- **The matrix, K2 and the two products are those of the text.** A call of read runs without end just where a row does. -/
def Claim : Prop := ∀ [Ext] [GlazeLasting.Arith.Laws], Laws
/-- **K2 bounds the matrix for each factor**: no real vector x has 20 |G^T x|^2 above 2^14 f cap |x|^2. -/
def Bounds : Prop := ∀ (k : Sizes) (G : List (List ℤ)) (n : ℕ) (L : Square), (∀ i < k.rows, G[i]!.length = n) → Dominant k.rows (scaled k G) L → ∀ x : ℕ → ℝ,
  20 * ∑ c ∈ range n, (∑ r ∈ range k.rows, (((G[r]!)[c]! : ℤ) : ℝ) * x r) ^ 2 ≤ 2 ^ 14 * (k.f : ℝ) * k.cap * ∑ r ∈ range k.rows, x r ^ 2
end Refine.GlazeLevers.Matrix
