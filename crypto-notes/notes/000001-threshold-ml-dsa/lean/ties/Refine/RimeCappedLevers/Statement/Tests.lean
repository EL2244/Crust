import Refine.RimeCappedLevers.Statement.World
/-! # Fit values, admission, the weights of the test and the samples of the key check (section 5)

A set of places is a list of numbers from 256 on and below 1,536. -/
noncomputable section
namespace Refine.RimeCappedLevers
open Classical Finset Rust Fips204 RimeCapped
open Whiteout (cosine)
variable (φ : Fns)

/-! ## Fit values -/
/-- c', if SampleInBall ends and gives the constant term 1. -/
def short (ctilde : Bytes) : Option R := ((φ.ball ctilde).filter (co · 0 = 1)).map (·.set 0 0)
/-- c', if the value is fit. -/
def fit (ctilde : Bytes) : Option R := (short φ ctilde).filter Passes

/-! ## Admission -/
def Admits (ρ : Row) (I : List ℕ) (c : R) : Prop :=
  let be (f b X : ℕ) : ℕ := (ρ.chi * f ^ 2 * b * X) ⌈/⌉ 2 ^ 39
  let y (a slope t : ℕ) : ℤ := 2 ^ 48 + (a : ℤ) * 2 ^ 33 - slope * Spec c t
  let y1 := y ρ.a1 (be ρ.f1 ρ.b1 ρ.X1); let y0 := y ρ.a2 (be ρ.f2 ρ.bA ρ.X2); let yW := y ρ.a2 (be ρ.f2 ρ.bW ρ.X2)
  let g (t : ℕ) : ℕ := (2 ^ 24 * be ρ.f2 (ρ.bB - ρ.bA) ρ.X2 * Spec c t) ⌈/⌉ (y0 t).toNat
  let kr (j : ℕ) : ℤ := 32 * ∑ t ∈ range 128, g t * cosine (j * (2 * t + 1) % 512)
  let A (r a b : ℕ) : ℤ := (if a = b then (2 ^ 60 - ρ.m * 2 ^ 36 : ℤ) else 0) - kr (Nat.dist (inRow I r)[a]! (inRow I r)[b]!)
  let P (y : ℕ → ℤ) := product ((List.range 128).map (y · |>.toNat))
  (∀ t < 128, 0 < y1 t ∧ 0 < y0 t ∧ 0 < yW t) ∧ ∑ t ∈ range 128, g t < 2 ^ 31 ∧ ∃ dg ∈ every 5 fun s => factor (A (s + 1)) ρ.m,
    let all := product (List.replicate 5 (P y1).1 ++ List.replicate 5 (P y0).1 ++ [(P yW).1] ++ (List.range 5).flatMap dg)
    (ρ.fm : ℚ) * 2 ^ (48 * 1408 + 150 * ρ.m - ρ.fe : ℤ) ≤ all.1 * 2 ^ (all.2 + 5 * (P y1).2 + 5 * (P y0).2 + (P yW).2)

/-! ## The weights of the test -/
namespace Row
variable (ρ : Row)
/-- b[p]. -/
def weight (I : List ℕ) (p : ℕ) : ℕ := if p < 256 then ρ.bW else if p ∈ I then ρ.bB else ρ.bA
end Row

/-! ## The samples of the key check -/
def terms (b : Bytes) : Option R := StateT.run' (s := b.drop 6) <|
  (List.range 48).foldlM (init := (.replicate _ 0 : R)) fun c n => do
    let x ← upTo (207 + n)
    pure ((c.setIfInBounds (208 + n) (co c (1 + x))).setIfInBounds (1 + x) (if (bytesToBits b)[n]! then -1 else 1))
/-- Line b: m places in each scored row. -/
def sets (m : ℕ) (b : Bytes) : Option (List ℕ) := StateT.run' (s := b) <| List.flatten <$>
  (List.range' 1 5).mapM fun r => List.map (256 * r + ·) <$>
    (List.range' (256 - m) m).foldlM (init := []) fun I i => do let x ← upTo i; pure (I ++ [if x ∈ I then i else x])
/-- Lines a and b: c' and the places of sample s. The purposes are CHECK = 16 and AGAIN = 19. -/
def sample (m : ℕ) (key label : Bytes) (s : ℕ) : Option (R × List ℕ) := do
  let tries := φ.block key 16 (3 * s) label :: (List.range' 1 15).map fun r => φ.block key 19 (16 * s + r) label
  let c ← tries.findSome? fun b => (terms b).filter Passes
  pure (c, ← sets m (φ.block key 16 (3 * s + 1) label ++ φ.block key 16 (3 * s + 2) label))
end Refine.RimeCappedLevers
