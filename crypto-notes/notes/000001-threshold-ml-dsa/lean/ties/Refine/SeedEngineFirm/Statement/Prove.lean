import Refine.SeedEngineFirm.Statement.Slots
import Refine.SeedEngine.Statement.Runs
/-! # Rows of an account and their folding

Section 4 of specs/exact-robust.md and section 3 of specs/frazil-robust.md, as far as check/prove.rs computes them. A claim is that of
the engine with no groups. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last)
namespace Prove
open Finset

/-- The ring over 2^n for rows, which read no points. -/
abbrev overTwo (n : ℕ) := fieldL 2 n

/-! ## Rows in one ring -/
/-- Row i is lin i plus the products up to its end. An input names a row and the product whose right factor it is. -/
structure Rows (R : Type) where
  (lin left right : List R)
  ends : List ℕ
  inputs : List (ℕ × ℕ)
namespace Rows
variable {R : Type} [CommRing R] (r : Rows R)
def product (a b : R) : Rows R := { r with left := r.left ++ [a], right := r.right ++ [b] }
def row (a : R) : Rows R := { r with lin := r.lin ++ [a], ends := r.ends ++ [r.left.length] }
def input (i k : ℕ) : Rows R := { r with inputs := r.inputs ++ [(i, k)] }
/-- A whole row, from its products and its linear part. -/
def append (y : List (R × R) × R) : Rows R := (y.1.foldl (fun r p => r.product p.1 p.2) r).row y.2
/-- The first product of row i, and the value of this row. -/
def start (i : ℕ) : ℕ := (0 :: r.ends).getD i 0
def value (i : ℕ) : R := ∑ k ∈ Ico (r.start i) (r.start (i + 1)), r.left.getD k 0 * r.right.getD k 0 + r.lin.getD i 0
def add (b : Rows R) : Rows R :=
  { r with lin := .zipWith (· + ·) r.lin b.lin, left := .zipWith (· + ·) r.left b.left, right := .zipWith (· + ·) r.right b.right }
def inner : List R := r.inputs.map fun a => r.value a.1
/-- The row of input k loses it, and its product takes it. -/
def enter (e : List R) : Rows R := r.inputs.zipIdx.foldl (init := r) fun r a =>
  { r with lin := r.lin.modify a.1.1 (· - e.getD a.2 0), right := r.right.set a.1.2 (e.getD a.2 0) }
def Zero : Prop := ∀ i < r.lin.length, r.value i = 0
/-- The first claim under the weights w. -/
def weigh (w : List R) : Parts R := ⟨[], [], (List.range r.lin.length).flatMap fun i =>
  (List.range' (r.start i) (r.start (i + 1) - r.start i)).map fun k => w.getD i 0 * r.left.getD k 0, r.right, -dot w r.lin⟩
/-- Ends rise, and inputs name rows and products. All rows have ended if Closed holds. -/
def Ok : Prop := r.ends.length = r.lin.length ∧ r.left.length = r.right.length ∧ r.lin.length + r.left.length + r.inputs.length < cap ∧
  (r.ends ++ [r.left.length]).Pairwise (· ≤ ·) ∧ ∀ a ∈ r.inputs, a.1 < r.lin.length ∧ a.2 < r.left.length
def Closed : Prop := r.start r.lin.length = r.left.length
end Rows

/-! ## Grids and stars -/
/-- The rows of a dot modulo p, and the first inputs for its lanes and for its right side. -/
structure Grid where
  (outer rows cols inner : ℕ)
  (left right lin : List Fs)
  (ends reads : Option ℕ)
namespace Grid
variable (g : Grid)
def value (n : ℕ) : Fs := let i := n / g.outer; let o := n % g.outer
  ∑ b ∈ range g.inner, g.left.getD ((i / g.cols * g.inner + b) * g.outer + o) 0 * g.right.getD ((i % g.cols * g.inner + b) * g.outer + o) 0 +
    g.lin.getD n 0
def values : List Fs := (List.range g.lin.length).map g.value
def add (b : Grid) : Grid :=
  { g with lin := .zipWith (· + ·) g.lin b.lin, left := .zipWith (· + ·) g.left b.left, right := .zipWith (· + ·) g.right b.right }
def enter (e : List Fs) : Grid :=
  { g with lin := g.ends.elim g.lin fun a => .zipWith (· - ·) g.lin (e.drop a), right := g.reads.elim g.right fun a => (e.drop a).take g.right.length }
/-- The claim c with the joined sides, where columns lie along the basis, under one weight for each row and lane. -/
def weigh (w : List P26) (c : Parts P26) : Parts P26 :=
  let each (f : ℕ → ℕ → P26) := (List.range (g.inner * g.outer)).map fun n => f (n / g.outer) (n % g.outer)
  { c with
    xw := c.xw ++ each fun b o => ∑ r ∈ range g.rows, w.getD (r * g.outer + o) 0 * inP (g.left.getD ((r * g.inner + b) * g.outer + o) 0)
    yw := c.yw ++ each fun b o => ∑ k ∈ range g.cols, genP ^ k * inP (g.right.getD ((k * g.inner + b) * g.outer + o) 0)
    z := c.z - ∑ n ∈ range (g.rows * g.outer), w.getD n 0 *
      ∑ k ∈ range g.cols, genP ^ k * inP (g.lin.getD ((n / g.outer * g.cols + k) * g.outer + n % g.outer) 0) }
def Ok (shorts : ℕ) : Prop := 0 < g.outer ∧ 0 < g.cols ∧ g.cols ≤ 26 ∧ g.left.length = g.rows * g.inner * g.outer ∧
  g.right.length = g.cols * g.inner * g.outer ∧ g.lin.length = g.rows * g.cols * g.outer ∧
  (∀ a ∈ g.ends, a + g.lin.length ≤ shorts) ∧ ∀ a ∈ g.reads, a + g.right.length ≤ shorts
end Grid

/-- The points of a bundle of degree m modulo 2^17: linear parts, and stars with their first lane, their right side and their left side. -/
structure Star where
  m : ℕ
  lin : List (Lam 17)
  lefts : List (ℕ × ℕ × List (Lam 17))
  rights : List (List (Lam 17))
namespace Star
variable (s : Star)
/-- Lane d count + i of a bundle stands in point i, times z^d. -/
def value (p : ℕ) : Lam 17 := s.lin.getD p 0 + (s.lefts.map fun a => ∑ i ∈ range 256 with (a.1 + i) % s.lin.length = p,
  zetaL s.m 17 ^ ((a.1 + i) / s.lin.length) * (starOf 256 a.2.2 (s.rights.getD a.2.1 [])).getD i 0).sum
def add (b : Star) : Star :=
  { s with
    lin := .zipWith (· + ·) s.lin b.lin
    lefts := .zipWith (fun x y => (x.1, x.2.1, .zipWith (· + ·) x.2.2 y.2.2)) s.lefts b.lefts
    rights := .zipWith (.zipWith (· + ·)) s.rights b.rights }
/-- The weight of a point, from ζ and then each ω, and that of a lane. -/
def point (w : List (Lam 17)) (p : ℕ) : Lam 17 := w.getD (1 + p / 256) 0 * w.getD 0 0 ^ (p % 256)
def lane (w : List (Lam 17)) (l : ℕ) : Lam 17 := point w (l % s.lin.length) * zetaL s.m 17 ^ (l / s.lin.length)
/-- The left factor for lane b of right side r. -/
def left (w : List (Lam 17)) (r b : ℕ) : Lam 17 := ((s.lefts.filter (·.2.1 = r)).map fun a =>
  ∑ i ∈ range 256, s.lane w (a.1 + i) * ((if b % 256 + i < 256 then 1 else -1) * a.2.2.getD (b - b % 256 + (b + i) % 256) 0)).sum
/-- The claim c with one product for each lane b of each right side. If 1 + ζ^256 is no unit, a multiple of the first factor of the
group of 256 lanes stays in each factor. -/
def weigh (w : List (Lam 17)) (c : Parts (Lam 17)) : Parts (Lam 17) :=
  { c with
    xw := c.xw ++ (s.rights.zipIdx.flatMap fun r => (List.range r.1.length).map fun b => s.left w r.2 b +
      if IsUnit (1 + w.getD 0 0 ^ 256) then 0 else w.getD 0 0 ^ (256 - b % 256) * s.left w r.2 (b - b % 256))
    yw := c.yw ++ s.rights.flatten
    z := c.z - ∑ p ∈ range s.lin.length, point w p * s.lin.getD p 0 }
def Ok : Prop := Degree s.m ∧ 0 < s.lin.length ∧ s.lefts.length < cap ∧ (∀ r ∈ s.rights, 0 < r.length ∧ 256 ∣ r.length) ∧
  ∀ a ∈ s.lefts, a.1 + 256 ≤ s.m * s.lin.length ∧ a.2.1 < s.rights.length ∧ a.2.2.length = (s.rights.getD a.2.1 []).length
end Star

/-! ## All rows of a statement -/
structure Book where
  k : Rows K
  f : Rows F
  p : Rows P26
  a : Rows (Lam 17)
  b : Rows (Lam 22)
  g : Rows Large.Six
  stars : List Star
  grids : List Grid
  shorts : ℕ
  spent : List (ℕ × ℕ × Fs)
/-- One value for each ring. -/
structure Six (β : Type → Type) where (k : β K) (f : β F) (p : β P26) (a : β (Lam 17)) (b : β (Lam 22)) (g : β Large.Six)
namespace Book
variable (y : Book)
def empty : Book := let e {R : Type} : Rows R := ⟨[], [], [], [], []⟩; ⟨e, e, e, e, e, e, [], [], 0, []⟩
/-- Rows, products and whole inputs in each ring. -/
def sizes : List (List ℕ) :=
  let size {R : Type} (r : Rows R) (rows products : ℕ) := [r.lin.length + rows, r.left.length + products, r.inputs.length]
  [size y.k 0 0, size y.f 0 0, size y.p (y.grids.map (·.lin.length)).sum (y.grids.map fun g => g.outer * g.inner).sum,
    size y.a (y.stars.map (·.lin.length)).sum (y.stars.map (·.rights.flatten.length)).sum, size y.b 0 0, size y.g 0 0]
def blocks : List (List ℕ) := y.sizes.map fun s => if s[1]! = 0 then [] else Full.least s[1]! 0
/-- All that two books of one shape share. -/
def shape := (y.sizes, y.shorts, y.spent, [y.k.ends, y.f.ends, y.p.ends, y.a.ends, y.b.ends, y.g.ends],
  y.stars.map (fun s => (s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)), s.rights.map (s.m * ·.length))),
  y.grids.map fun g => ([g.outer, g.rows, g.cols, g.inner], g.ends, g.reads))
def add (b : Book) : Book :=
  { y with
    k := y.k.add b.k, f := y.f.add b.f, p := y.p.add b.p, a := y.a.add b.a, b := y.b.add b.b, g := y.g.add b.g
    stars := .zipWith Star.add y.stars b.stars, grids := .zipWith Grid.add y.grids b.grids }
/-- The inner values modulo p, with zeros where no grid ends, and those of each ring. -/
def shortInner : List Fs := y.grids.foldl (init := .replicate y.shorts 0) fun l g =>
  g.ends.elim l fun a => l.take a ++ g.values ++ l.drop (a + g.lin.length)
def inner : Six List := ⟨y.k.inner, y.f.inner, y.p.inner, y.a.inner, y.b.inner, y.g.inner⟩
def enter (s : List Fs) (e : Six List) : Book :=
  let lin := y.spent.foldl (fun l a => l.modify a.1 (· + inP (s.getD a.2.1 0 * a.2.2))) y.p.lin
  { y with
    k := y.k.enter e.k, f := y.f.enter e.f, p := { y.p with lin := lin }.enter e.p, a := y.a.enter e.a, b := y.b.enter e.b, g := y.g.enter e.g
    grids := y.grids.map (·.enter s) }
def Zero : Prop := y.k.Zero ∧ y.f.Zero ∧ y.p.Zero ∧ y.a.Zero ∧ y.b.Zero ∧ y.g.Zero ∧
  (∀ s ∈ y.stars, ∀ p < s.lin.length, s.value p = 0) ∧ ∀ g ∈ y.grids, ∀ v ∈ g.values, v = 0
/-- The claim of some rows under the next weights, and the same after parts that draw n weights each. -/
def drawn {R : Type} [CommRing R] (C : Checks R) (r : Rows R) (t : Tape) (i : ℕ) : Option (Parts R × ℕ) :=
  (C.draw t r.lin.length i).map fun w => (r.weigh w.1, w.2)
def more {R β : Type} (C : Checks R) (t : Tape) (n : β → ℕ) (step : β → List R → Parts R → Parts R) (l : List β) (c : Parts R × ℕ) :
    Option (Parts R × ℕ) := l.foldlM (init := c) fun c a => (C.draw t (n a) c.2).map fun w => (step a w.1 c.1, w.2)
/-- A claim with products ends in x₀. -/
def ended {R : Type} [_root_.Zero R] (c : Parts R) (x₀ : List R) : Parts R :=
  if c.xw = [] then c else { c with xw := c.xw ++ [x₀.getD 0 0], yw := c.yw ++ [0] }
/-- The weights of the stars, in turn from place i on. -/
def zetas (t : Tape) (i : ℕ) : List (Lam 17) := (List.range y.stars.length).map fun n =>
  (SeedEngineFirm.drawn 17 t 1 (i + 704 * ((y.stars.take n).map fun s => 1 + upto s.lin.length 256).sum)).getD 0 0
/-- The first claims of all rings, the place after their weights, and each ζ. -/
def weigh (t : Tape) (i : ℕ) (last : Six List) : Option (Six Parts × ℕ × List (Lam 17)) := do
  let k ← drawn checkK y.k t i
  let f ← drawn checkF y.f t k.2
  let p ← drawn checkP y.p t f.2 >>= more checkP t (fun g => g.rows * g.outer) Grid.weigh y.grids
  let a₀ ← drawn (overTwo 17).toChecks y.a t p.2
  let a ← more (overTwo 17).toChecks t (fun s => 1 + upto s.lin.length 256) Star.weigh y.stars a₀
  let b ← drawn (overTwo 22).toChecks y.b t a.2
  let g ← drawn checkLarge y.g t b.2
  pure (⟨ended k.1 last.k, ended f.1 last.f, ended p.1 last.p, ended a.1 last.a, ended b.1 last.b, ended g.1 last.g⟩, g.2, y.zetas t a₀.2)
structure Ok : Prop where
  rows : y.k.Ok ∧ y.f.Ok ∧ y.p.Ok ∧ y.a.Ok ∧ y.b.Ok ∧ y.g.Ok
  parts : (∀ s ∈ y.stars, s.Ok) ∧ (∀ g ∈ y.grids, g.Ok y.shorts) ∧ ∀ a ∈ y.spent, a.1 < y.p.lin.length ∧ a.2.1 < y.shorts
  size : y.sizes.flatten.sum + y.shorts + y.stars.length + y.grids.length + y.spent.length +
    (y.grids.map fun g => g.left.length + g.right.length).sum + (y.stars.map fun s => (s.lefts.map (·.2.2.length)).sum).sum < cap
def Closed : Prop := y.k.Closed ∧ y.f.Closed ∧ y.p.Closed ∧ y.a.Closed ∧ y.b.Closed ∧ y.g.Closed
end Book
/-- x Y - Z + ϑ (X - x), where only a shadow takes x off, or -Z. -/
def delta {R : Type} [CommRing R] (C : Checks R) (c : Parts R) (x : R) (shadow : Bool) (t : Tape) (i : ℕ) : Option (R × ℕ) :=
  if c.xw = [] then some (-c.z, i) else (C.draw t 1 i).map fun a =>
    (x * c.yw.getD 0 0 - c.z + a.1.getD 0 0 * (c.xw.getD 0 0 - if shadow then x else 0), a.2)

/-! ## The rows of a check -/
section Told
variable {R T : Type} [CommRing R] (C : Field R T) (P : Plan) (t : Test) (x : Mem) (j : ℕ) (σ : ℕ → Slots.Claims R) (rest : ℕ → List R)
/-- The weight of the sender at a slot. -/
def at' (s : ℕ) : R := C.weight P.terms (preparers P) j s
/-- The rows of level l, one for each node from 1 on. -/
def level (l : ℕ) : List (List (R × R) × R) := let b := Slots.blocks t l
  (List.range' 1 (2 * b - 2)).map fun m => (((σ l).mapIdx fun s p =>
    let c := (p x.points).laid C.toChecks b; let n := (p x.points).size C.toChecks b
    (List.range n).map fun i => (at' C P j s * fold C.nodes b n (c.X ()) (C.nodes m) i, fold C.nodes b n (c.Y ()) (C.nodes m) i)).flatten,
  (rest l).getD (m - 1) 0 - at' C P j 0 *
    ((step P (nats t.levels.val)[l]!).mask.elim [] fun a => C.values (x.points a.val)).getD (m - 1) 0)
def levels (n : ℕ) (r : Rows R) : Rows R := ((List.range n).flatMap (level C P t x j σ rest)).foldl Rows.append r
/-- The rows after the levels, on the last claims cs and the replies o to Open: inner forms, Open and the tally. -/
def tally (cs : List (Parts R)) (o : ℕ → R) (shadow : Bool) (r : Rows R) : Rows R :=
  let lasts := t.lasts.val.zipIdx
  let entry (f : Parts R → List R) (s : ℕ) := cs[s]?.elim 0 fun p => (f p).getD 0 0
  let formed := if t.lasts.val = [] then cs.zipIdx.filter (·.1.xw ≠ []) else []
  let part (s : ℕ) := ((lasts.filter (·.1.slot.val = s)).map fun a => o a.2 * entry (·.yw) s).sum - cs[s]?.elim 0 (·.z)
  let r₁ := (formed.map fun p => (p.1.xw.zip p.1.yw, -p.1.z)).foldl Rows.append r
  let r₂ := (lasts.map fun a => ([], at' C P j a.1.slot.val * entry (·.xw) a.1.slot.val +
    (rest (t.levels.val.length + a.2)).getD 0 0)).foldl Rows.append r₁
  let r₃ := lasts.foldl (init := r₂) fun r a =>
    r.product (at' C P j a.1.slot.val * Slots.head C x a.1.blind) (entry (·.xw) a.1.slot.val - if shadow then o a.2 else 0)
  let r₄ := t.rows.val.zipIdx.foldl (init := r₃) fun u b => b.1.elim u fun a =>
    let u' := u.product (at' C P j b.2 * Slots.head C x a) (part b.2)
    (formed.findIdx? (·.2 = b.2)).elim u' fun n => u'.input (r.lin.length + n) u.left.length
  r₄.row ((rest (t.levels.val.length + t.lasts.val.length)).getD 0 0)
end Told

end Prove
end Refine.SeedEngineFirm
