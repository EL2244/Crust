import Refine.SeedEngine.Statement.Large
import MoulinTables.Statement.KeyValues
import Rust.Frazil.Funs.KeygenRoots
import Rust.Frazil.Funs.KeygenTree
/-! # Digits and comparisons of key generation

Section 3 of specs/frazil.md, on points modulo P. The opened values come from the coordinator, so the claims hold for all
values under P, which are those that a reply can bring. -/
noncomputable section
namespace Refine.Frazil.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Classical
open Refine.SeedEngine.Large (P Fp RedP resP)
open _root_.MoulinTables (cubeRoot tritOf testBit)
open seed_engine (Abort)

/-- Words as residues, and words that hold these residues. -/
def residues (l : List U64) : List Fp := l.map resP
def Hold (v : List U64) (l : List Fp) : Prop := nats v = l.map ZMod.val
/-- A pass if p holds, and else the refusal Test. -/
def orTest (p : Prop) : core.result.Result Unit Abort := if p then .Ok () else .Err .Test

/-! ## Digits -/
def Square (y : Fp) : Prop := y ≠ 0 ∧ IsSquare y
def Cube (y : Fp) : Prop := y ≠ 0 ∧ ∃ c, c ^ 3 = y
/-- The root r ≤ (P - 1) / 2 of a square. -/
def root (y : Fp) : Fp := epsilon fun r => r.val ≤ (P - 1) / 2 ∧ r ^ 2 = y
/-- 1 / r and 1 / c, or 0 where the test fails. -/
def overRoot (y : Fp) : Fp := if Square y then (root y)⁻¹ else 0
def overCube (y : Fp) : Fp := if Cube y then (cubeRoot y)⁻¹ else 0
/-- (a / r + 1) / 2, and (a / c - b / c²) / 142677775827555 for a point b of a². -/
def bitPoint (a y : Fp) : Fp := (a * overRoot y + 1) * 2⁻¹
def tritPoint (a b y : Fp) : Fp := (a * overCube y - b * overCube y ^ 2) * 142677775827555⁻¹
def bitPoints (a y : List Fp) : List Fp := List.zipWith bitPoint a y
def tritPoints (a b y : List Fp) : List Fp := (List.range y.length).map fun i => tritPoint a[i]! b[i]! y[i]!

/-! ## Comparisons -/
/-- A node (lt, eq), and the nodes that compare w bits with y. -/
abbrev Node := Fp × Fp
def leaves (w : ℕ) (x : List Fp) (y : ℕ) : List Node :=
  (List.range w).map fun i => if y.testBit i then (1 - x[i]!, x[i]!) else (0, 1 - x[i]!)
/-- The products of a level with w nodes, and its forms: left factor, right factor and linear part. -/
def products (w : ℕ) : ℕ := 2 * (w / 2) - 1
def formsOf (v : List Node) : List (Fp × Fp × Fp) := (List.range (v.length / 2)).flatMap fun i =>
  let low := v[2 * i]!; let high := v[2 * i + 1]!
  (high.2, low.1, high.1) :: if i = 0 then [] else [(high.2, low.2, 0)]
/-- The next level, from the kept values of these forms. A last single node moves up. -/
def joinedOf (v : List Node) (kept : List Fp) : List Node := (List.range ((v.length + 1) / 2)).map fun i =>
  if 2 * i + 1 = v.length then v[2 * i]! else if i = 0 then (kept[0]!, 0) else (kept[2 * i - 1]!, kept[2 * i]!)
/-- Comparisons of one width. -/
structure Level where
  width : ℕ
  rows : List (List Node)
def Level.add (T : Level) (x : List Fp) (y : ℕ) : Level := { T with rows := T.rows ++ [leaves T.width x y] }
def Level.forms (T : Level) : List (Fp × Fp × Fp) := T.rows.flatMap formsOf
def Level.take (T : Level) (kept : List Fp) : Level :=
  ⟨(T.width + 1) / 2, T.rows.mapIdx fun c row => joinedOf row (kept.drop (c * products T.width))⟩
/-- The tree t holds the level T, row after row. -/
structure IsLevel (t : keygen.tree.Tree) (T : Level) : Prop where
  width : t.width.val = T.width ∧ ∀ row ∈ T.rows, row.length = T.width
  nodes : t.nodes.val.map (nats ·.val) = T.rows.flatten.map fun x => [x.1.val, x.2.val]
/-- The nodes after n levels, if each kept value is the value of its form. -/
def settle : ℕ → List Node → List Node
  | 0, v => v
  | n + 1, v => settle n (joinedOf v ((formsOf v).map fun x => x.1 * x.2.1 + x.2.2))
/-- The w bits of x, the lowest first. -/
def bitsOf (w x : ℕ) : List Fp := (List.range w).map fun i => if x.testBit i then 1 else 0
/-- b = first - second + [D < y]. -/
def verdictBit (first second : Fp) (D y : ℕ) : Fp := first - second + if D < y then 1 else 0

/-! ## Claims -/
variable [X : Ext]
/-- **The calls of roots.rs** append one point for each opened value, and refuse unless all are squares, or cubes, other than zero. -/
def Roots : Prop := ∀ (a b y : Slice U64) (out : alloc.vec.Vec U64) l, RedP a.val → RedP y.val → Hold out.val l →
  y.val.length ≤ a.val.length → out.val.length + y.val.length < 2 ^ 30 →
  keygen.roots.bits a y out ⦃ r out' => r = orTest (∀ x ∈ residues y.val, Square x) ∧
    Hold out'.val (l ++ bitPoints (residues a.val) (residues y.val)) ⦄ ∧
  (RedP b.val → y.val.length ≤ b.val.length → keygen.roots.trits a b y out ⦃ r out' => r = orTest (∀ x ∈ residues y.val, Cube x) ∧
    Hold out'.val (l ++ tritPoints (residues a.val) (residues b.val) (residues y.val)) ⦄)

/-- **The values are bits and trits.** On the true square of a, the bit tells in which half a lies. On the true square and cube, the
trit is that of the model, and it is -1, 0 or 1. -/
def Digits : Prop := ∀ a : Fp, a ≠ 0 → Square (a ^ 2) ∧ Cube (a ^ 3) ∧
  bitPoint a (a ^ 2) = (if a.val ≤ (P - 1) / 2 then 1 else 0) ∧ tritPoint a (a ^ 2) (a ^ 3) = tritOf (a ^ 3) a ∧
  tritPoint a (a ^ 2) (a ^ 3) ∈ ({-1, 0, 1} : Set Fp)

/-- **The calls of tree.rs,** on widths up to 64 and up to 64 rows. -/
def Trees : Prop := (∀ w n : Usize, w.val ≤ 64 → n.val ≤ 64 → keygen.tree.Tree.new w n ⦃ t => IsLevel t ⟨w.val, []⟩ ⦄) ∧
  (∀ w : Usize, 2 ≤ w.val → keygen.tree.products w ⦃ r => r.val = products w.val ⦄) ∧
  ∀ t T, IsLevel t T → T.width ≤ 64 → T.rows.length ≤ 64 →
    (∀ (x : Slice U64) (y : U64), RedP (x.val.take T.width) → T.width ≤ x.val.length →
      keygen.tree.Tree.add t x y ⦃ t' => IsLevel t' (T.add (residues x.val) y.val) ⦄) ∧
    (2 ≤ T.width → keygen.tree.Tree.forms t ⦃ f =>
        Hold f.left.val (T.forms.map (·.1)) ∧ Hold f.right.val (T.forms.map (·.2.1)) ∧ Hold f.linear.val (T.forms.map (·.2.2)) ⦄ ∧
      T.forms.length = T.rows.length * products T.width ∧
      ∀ kept : Slice U64, RedP kept.val → T.rows.length * products T.width ≤ kept.val.length →
        keygen.tree.Tree.take t kept ⦃ t' => IsLevel t' (T.take (residues kept.val)) ⦄)

/-- **The trees compare.** A level that takes the values of its forms moves each row on by one step. On the bits of x, the lowest node ends
as [x < y]. So on true values b is the bit of the model's masked test. -/
def Compares : Prop :=
  (∀ T : Level, (∀ row ∈ T.rows, row.length = T.width) → (T.take (T.forms.map fun x => x.1 * x.2.1 + x.2.2)).rows = T.rows.map (settle 1)) ∧
  (∀ w n x y, 1 ≤ w → w ≤ 2 ^ n → x < 2 ^ w → y < 2 ^ w → (settle n (leaves w (bitsOf w x) y)).map (·.1) = [if x < y then 1 else 0]) ∧
  ∀ Y y R : Fp, let D := (Y + R).val
    verdictBit (if R.val < D + 1 then 1 else 0) (if R.val < (Y + R - y).val then 1 else 0) D y.val = (testBit Y y R : ℤ)

end Refine.Frazil.Keygen
