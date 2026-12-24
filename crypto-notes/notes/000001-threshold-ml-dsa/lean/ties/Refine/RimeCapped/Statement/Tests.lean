import Mathlib.Algebra.Order.Floor.Div
import Refine.RimeCapped.Statement.Samplers
/-! # Filters, admission, the test and the key check (sections 5 and 6)

A set of places is a list of numbers below 1,536. -/
noncomputable section
namespace Refine.RimeCapped
open Classical Finset Rust Fips204
open Whiteout (cosine spectrum)

/-! ## Challenges -/
/-- Coefficient i. -/
def co (w : R) (i : ℕ) : ℤ := w[i]!
/-- Entry b of row i of the matrix of the product by c in Z[X]/(X^256 + 1). -/
def turn (c : R) (i b : ℕ) : ℤ := if b ≤ i then co c (i - b) else -co c (256 + i - b)
/-- The product of c with each polynomial of x, over the integers. -/
def times (c : R) (x : ℕ → ℤ) (p : ℕ) : ℤ := ∑ b ∈ range 256, turn c (p % 256) b * x (256 * (p / 256) + b)
/-- Coefficient j of c c*. -/
def auto (c : R) (j : ℕ) : ℤ := ∑ a ∈ range 256, co c a * turn c a j
def Spec (c : R) (t : ℕ) : ℕ := spectrum c.get (.ofNat 128 t)
def Passes (c : R) : Prop := ∑ j ∈ Ico 1 128, auto c j ^ 2 ≤ 2048 ∧ ∀ t < 128, Spec c t ≤ 2 ^ 8 * 490
/-- The places of I in row r, as numbers below 256. -/
def inRow (I : List ℕ) (r : ℕ) : List ℕ := (I.filter (· / 256 = r)).map (· % 256)

/-! ## A certified factor -/
def squares (l : List ℤ) : ℤ := (l.map (· ^ 2)).sum
/-- The row of the factor below the rows L. -/
def nextRow (A : ℕ → ℕ → ℤ) (L : List (List ℤ)) : Option (List ℤ) := do
  let i := L.length
  let x ← (List.range i).foldlM (init := []) fun (x : List ℤ) j =>
    let v := (A i j - ∑ l ∈ range j, x[l]! * (L[j]!)[l]!).tdiv (L[j]!)[j]!
    if |v| ≤ 2 ^ 30 ∧ squares (x ++ [v]) ≤ 2 ^ 60 then some (x ++ [v]) else none
  if A i i - squares x < 2 ^ 40 then none else some (x ++ [(A i i - squares x).sqrt])
/-- Factor, which reads the entries on and below the diagonal. -/
def factor (A : ℕ → ℕ → ℤ) (n : ℕ) : Option (List ℕ) := do
  let L ← (List.range n).foldlM (init := []) fun L _ => (nextRow A L).map (L ++ [·])
  pure ((List.range n).map fun i => (L[i]!)[i]!.toNat)

/-! ## Admission -/
/-- The product of a list as a pair (v, x) for v 2^x, by Times from (2^62, -62) on. -/
def product (l : List ℕ) : ℕ × ℤ :=
  l.foldl (fun p y => let s := (p.1 * y).size - 63; ((p.1 * y) >>> s, p.2 + s)) (2 ^ 62, -62)
def Admits (ρ : Row) (I : List ℕ) (c : R) : Prop :=
  let be (f b X : ℕ) : ℕ := (ρ.chi * f ^ 2 * b * X) ⌈/⌉ 2 ^ 39
  let y (a slope t : ℕ) : ℤ := 2 ^ 48 + (a : ℤ) * 2 ^ 33 - slope * Spec c t
  let y1 := y ρ.a1 (be ρ.f1 ρ.b1 ρ.X1); let y0 := y ρ.a2 (be ρ.f2 ρ.bA ρ.X2)
  let g (t : ℕ) : ℕ := (2 ^ 24 * be ρ.f2 (ρ.bB - ρ.bA) ρ.X2 * Spec c t) ⌈/⌉ (y0 t).toNat
  let kr (j : ℕ) : ℤ := 32 * ∑ t ∈ range 128, g t * cosine (j * (2 * t + 1) % 512)
  let A (r a b : ℕ) : ℤ := (if a = b then (2 ^ 60 - ρ.m * 2 ^ 36 : ℤ) else 0) - kr (Nat.dist (inRow I r)[a]! (inRow I r)[b]!)
  let P1 := product ((List.range 128).map (y1 · |>.toNat)); let P0 := product ((List.range 128).map (y0 · |>.toNat))
  (∀ t < 128, 0 < y1 t ∧ 0 < y0 t) ∧ ∑ t ∈ range 128, g t < 2 ^ 31 ∧ ∃ dg ∈ every 6 fun r => factor (A r) ρ.m,
    let P := product (List.replicate 5 P1.1 ++ List.replicate 6 P0.1 ++ (List.range 6).flatMap dg)
    (ρ.fm : ℚ) * 2 ^ (48 * 1408 + 180 * ρ.m - ρ.fe : ℤ) ≤ P.1 * 2 ^ (P.2 + 5 * P1.2 + 6 * P0.2)

/-! ## Shift and test. A piece or shift has its first part at the places below 1,280, and its second part after them. -/
namespace Row
variable (ρ : Row)
def weight (I : List ℕ) (p : ℕ) : ℤ := if p ∈ I then ρ.bB else ρ.bA
/-- E, for the shift W. -/
def energy (W : ℕ → ℤ) (I : List ℕ) : ℤ :=
  ρ.f1 ^ 2 * ρ.b1 * ∑ p ∈ range 1280, W p ^ 2 + ρ.f2 ^ 2 * ∑ p ∈ range 1536, ρ.weight I p * W (1280 + p) ^ 2
/-- e, for the nonce (y, n). -/
def exponent (y n W : ℕ → ℤ) (I : List ℕ) : ℤ :=
  2 ^ 21 * (ρ.f1 * ρ.b1 * ∑ p ∈ range 1280, y p * W p + ρ.f2 * ∑ p ∈ range 1536, ρ.weight I p * n p * W (1280 + p)) +
    ρ.energy W I + 2 ^ 65 * ρ.lm
end Row
/-- Accept, on the integer U of twelve bytes. The difference of numbers stops at zero. -/
def Accepts (e : ℤ) (U : ℕ) : Prop := e ≤ 0 ∨ e < 2 ^ 87 ∧ U < (exp (2 ^ 35 * e.toNat) 11 7).2 >>> 31 - 2 ^ 24

/-! ## The key check -/
/-- Line 1. -/
def Row.Short (ρ : Row) (x : ℕ → ℤ) : Prop :=
  (∀ p < 1280, -2 ^ ρ.nb1 ≤ x p ∧ x p < 2 ^ ρ.nb1) ∧ (∀ p < 1536, -2 ^ ρ.nb2 ≤ x (1280 + p) ∧ x (1280 + p) < 2 ^ ρ.nb2) ∧
  ρ.a1 * ρ.X2 * ∑ p ∈ range 1280, x p ^ 2 + ρ.a2 * ρ.X1 * ∑ p ∈ range 1536, x (1280 + p) ^ 2 ≤ ρ.nr * ρ.X1 * ρ.X2
/-- Reads bytes until one is at most i, and fails if they run out. -/
def upTo (i : ℕ) : StateT Bytes Option ℕ := fun b => match b.dropWhile (i < ·.val) with | [] => none | x :: rest => some (x, rest)
/-- Lines 4 and 5: the challenge and the places of a sample. -/
def sample (m : ℕ) (b : Bytes) : Option (R × List ℕ) := StateT.run' (s := b.drop 8) do
  let c ← (List.range 49).foldlM (init := (.replicate _ 0 : R)) fun c n => do
    let j ← upTo (207 + n)
    pure ((c.setIfInBounds (207 + n) (co c j)).setIfInBounds j (if (bytesToBits b)[n]! then -1 else 1))
  let I ← (List.range 6).mapM fun r => List.map (256 * r + ·) <$>
    (List.range' (256 - m) m).foldlM (init := []) fun I i => do let x ← upTo i; pure (I ++ [if x ∈ I then i else x])
  pure (c, I.flatten)
/-- Line 6: the sample b raises the hits at level z. -/
def Row.Hit (ρ : Row) (x : ℕ → ℤ) (b : Bytes) (z : ℕ) : Prop :=
  ∀ y ∈ sample ρ.m b, Passes y.1 ∧ 2 ^ 56 * (ρ.lv + z * ρ.dl) < ρ.energy (times y.1 x) y.2
/-- The hits at level z among the samples from number a on and below e. -/
def hits (φ : Fns) (ρ : Row) (x : ℕ → ℤ) (key label : Bytes) (a e z : ℕ) : ℕ := #{s ∈ Ico a e |
  ρ.Hit x (φ.block key 16 (3 * s) label ++ φ.block key 16 (3 * s + 1) label ++ φ.block key 16 (3 * s + 2) label) z}
end Refine.RimeCapped
