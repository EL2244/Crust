import Refine.RimeEarned.Statement.World
/-! # Fit values, candidates, admission, the test and the samples of a key check (section 4)

A set of places is a list of numbers from 256 on and below 256 k. A rest or shift has its first part at the places below 256 l,
and its second part after them. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
open Whiteout (cosine)
variable (φ : Fns) (ρ : Row)

/-! ## Fit values and candidates -/
def Passes (c : R) : Prop := ∑ j ∈ Ico 1 128, auto c j ^ 2 ≤ ρ.sq ∧ ∀ t < 128, Spec c t ≤ ρ.peak
/-- c', if SampleInBall ends and gives the constant term 1. -/
def short (ctilde : Bytes) : Option R := ((φ.ball ρ.P ctilde).filter (co · 0 = 1)).map (·.set 0 0)
/-- c', if the value is fit. -/
def fit (ctilde : Bytes) : Option R := (short φ ρ ctilde).filter (Passes ρ)
/-- The sum of the ranks plus 3 for each member. -/
def cost (n : List ℕ) : ℕ := (n.map (· + 3)).sum
/-- Moves: all sets of at most five ranks, as rising lists, by their cost and then in lexicographic order. -/
def moves : List (List ℕ) :=
  ((List.range 16).sublists.filter (·.length ≤ 5)).insertionSort fun a b => cost a < cost b ∨ cost a = cost b ∧ a ≤ b

/-! ## Admission -/
def Admits (I : List ℕ) (c : R) : Prop :=
  let be (b X : ℕ) : ℕ := (ρ.chi * b * X) ⌈/⌉ 2 ^ 19
  let y (a slope t : ℕ) : ℤ := 2 ^ 48 + (a : ℤ) * 2 ^ 33 - slope * Spec c t
  let y1 := y ρ.a1 (be ρ.b1 ρ.X1); let y0 := y ρ.a2 (be ρ.bA ρ.X2); let yW := y ρ.a2 (be ρ.bW ρ.X2)
  let g (t : ℕ) : ℕ := (2 ^ 24 * be (ρ.bB - ρ.bA) ρ.X2 * Spec c t) ⌈/⌉ (y0 t).toNat
  let kr (j : ℕ) : ℤ := 32 * ∑ t ∈ range 128, g t * cosine (j * (2 * t + 1) % 512)
  let A (r a b : ℕ) : ℤ := (if a = b then (2 ^ 60 - ρ.m * 2 ^ 36 : ℤ) else 0) - kr (Nat.dist (inRow I r)[a]! (inRow I r)[b]!)
  let P (y : ℕ → ℤ) := product ((List.range 128).map (y · |>.toNat))
  (∀ t < 128, 0 < y1 t ∧ 0 < y0 t ∧ 0 < yW t) ∧ ∑ t ∈ range 128, g t < 2 ^ 31 ∧ ∃ dg ∈ every (ρ.k - 1) fun s => factor (A (s + 1)) ρ.m,
    let all := product (List.replicate ρ.l (P y1).1 ++ List.replicate (ρ.k - 1) (P y0).1 ++ [(P yW).1] ++ (List.range (ρ.k - 1)).flatMap dg)
    (ρ.fm : ℚ) * 2 ^ (48 * 128 * (ρ.l + ρ.k) + 30 * ρ.nR - ρ.fe : ℤ) ≤
      all.1 * 2 ^ (all.2 + ρ.l * (P y1).2 + (ρ.k - 1 : ℕ) * (P y0).2 + (P yW).2)

/-! ## The test and the range test -/
namespace Row
/-- b[p]. -/
def weight (I : List ℕ) (p : ℕ) : ℕ := if p < 256 then ρ.bW else if p ∈ I then ρ.bB else ρ.bA
/-- E, for the shift W. -/
def energy (W : ℕ → ℤ) (I : List ℕ) : ℤ :=
  ρ.b1 * ∑ p ∈ range (256 * ρ.l), W p ^ 2 + ∑ p ∈ range ρ.nP, ρ.weight I p * W (256 * ρ.l + p) ^ 2
/-- e', for the nonce (y, n). -/
def power (y n W : ℕ → ℤ) (I : List ℕ) : ℤ :=
  2 ^ 11 * ρ.den * (ρ.b1 * ∑ p ∈ range (256 * ρ.l), y p * W p + ∑ p ∈ range ρ.nP, ρ.weight I p * n p * W (256 * ρ.l + p)) +
    ρ.energy W I + 2 ^ 45 * ρ.lm * ρ.den ^ 2
/-- e, for the rest X and c'. -/
def exponent (X : ℕ → ℤ) (c : R) (y n : ℕ → ℤ) (I : List ℕ) : ℤ :=
  2 ^ 20 * ((ρ.power y n (times c X) I).toNat ⌈/⌉ ρ.den ^ 2 : ℕ)
/-- den times the least integer at or above 20 times the root of R. -/
def reach (R : ℕ) : ℕ := ρ.den * ((400 * R - 1).sqrt + 1)
/-- (E2) -/
def InRange (X : ℕ → ℤ) : Prop := (∀ p < 256 * ρ.l, |X p| ≤ ρ.reach ρ.X1) ∧ ∀ p < ρ.nP, |X (256 * ρ.l + p)| ≤ ρ.reach ρ.X2
end Row

/-! ## Samples of a key check -/
/-- Terms, for n terms. -/
def terms (n : ℕ) (b : Bytes) : Option R := StateT.run' (s := b.drop 8) <|
  (List.range n).foldlM (init := (.replicate _ 0 : R)) fun c a => do
    let x ← upTo (255 - n + a)
    pure ((c.setIfInBounds (256 - n + a) (co c (1 + x))).setIfInBounds (1 + x) (if (bytesToBits b)[a]! then -1 else 1))
/-- Line b: m places in each scored row. -/
def sets (b : Bytes) : Option (List ℕ) := StateT.run' (s := b) <| List.flatten <$>
  (List.range' 1 (ρ.k - 1)).mapM fun r => List.map (256 * r + ·) <$>
    (List.range' (256 - ρ.m) ρ.m).foldlM (init := []) fun I i => do let x ← upTo i; pure (I ++ [if x ∈ I then i else x])
/-- Lines a and b: c' and the places of sample s. The purposes are CHECK = 16 and AGAIN = 19. -/
def sample (key label : Bytes) (s : ℕ) : Option (R × List ℕ) := do
  let lb := φ.H "part" [label, le 8 (s / 2 ^ 20)]; let s' := s % 2 ^ 20
  let c ← (List.range 256).findSome? fun r => (terms (ρ.P.tau - 1) (φ.block key 19 (256 * s' + r) lb)).filter (Passes ρ)
  pure (c, ← sets ρ ((List.range 3).flatMap fun a => φ.block key 16 (3 * s' + a) lb))
/-- Line c: the hits at level z among the samples from number a on and below e, for E at den = 1. -/
def hits (x : ℕ → ℤ) (key label : Bytes) (a e z : ℕ) : ℕ := #{s ∈ Ico a e |
  ∀ y ∈ sample φ ρ key label s, 2 ^ 36 * (ρ.lv + z * ρ.dl) < ρ.energy (times y.1 x) y.2}
end Refine.RimeEarned
