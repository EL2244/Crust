import Ogive.Statement.Rows
/-! # The working values of Round fit their words

The definitions below repeat the steps of Statement/Grid and say of each value that it fits a word of 128 bits, as Lemma 3 (a) of proofs/ogive-integers.md
does. The product X KAP in scale has up to 158 bits, so a program takes it in two halves of KAP. -/
noncomputable section
namespace Ogive
open Common

/-- Both factors of a call of mul fit 128 bits, and their product lies under 2^255, so the result fits too. -/
def MulFits (a b : ℕ) : Prop := a < 2 ^ 128 ∧ b < 2 ^ 128 ∧ a * b < 2 ^ 255
/-- Each step of Exp(x, s, n) fits, and ev - od does not go below zero. The squarings of the first half count only if the caller reads this half. -/
def ExpFits (x s n : ℕ) (both : Prop) : Prop :=
  let x2 := mul x x
  let y (k : ℕ) := (List.range' k (n - k)).foldr (fun k y => (INV (2 * k) + mul y.1 x2, INV (2 * k + 1) + mul y.2 x2)) (INV (2 * n), INV (2 * n + 1))
  let od := mul (y 0).2 x
  let square (v j : ℕ) := MulFits ((fun p => mul p p)^[j] v) ((fun p => mul p p)^[j] v)
  MulFits x x ∧ (∀ k ≤ n, MulFits (y k).1 x2 ∧ MulFits (y k).2 x2) ∧ MulFits (y 0).2 x ∧ od ≤ (y 0).1 ∧ (y 0).1 + od < 2 ^ 128 ∧
    ∀ j < s, square ((y 0).1 - od) j ∧ (both → square ((y 0).1 + od) j)
namespace Grid
variable (γ : Grid)
/-- The argument of scale has at most 30 bits, and the value fits. -/
def ScaleFits (X : ℕ) : Prop := X < 2 ^ 30 ∧ γ.scale X < 2 ^ 128
/-- The constants KAP, gam, lam, gam lam and c0 fit. -/
def ConstantsFit : Prop := γ.KAP < 2 ^ 128 ∧ γ.ScaleFits (γ.D ^ 2) ∧ γ.ScaleFits (2 * γ.D) ∧ ExpFits (γ.scale (γ.D ^ 2) >>> 4) 5 7 False ∧
  ExpFits (γ.scale (2 * γ.D)) 0 7 False ∧ ExpFits (γ.scale (γ.D ^ 2) >>> 6) 4 7 False ∧ MulFits γ.gam γ.lam ∧
  MulFits (γ.c * 2 ^ 63) (Exp (γ.scale (γ.D ^ 2) >>> 6) 4 7).2
/-- Each product of Side fits, also in the last turn, whose values no weight reads. -/
def SideFits (Tm g1 g2 w a cx : ℕ) : Prop :=
  let start := if cx = 0 then (mul w Tm, mul a γ.lam) else if cx = 1 then (w, mul a Tm) else (w, a)
  let next (i : ℕ) := if cx = i + 2 then g1 else if cx = i + 1 then g2 else γ.gam
  MulFits w Tm ∧ MulFits a γ.lam ∧ MulFits a Tm ∧ ∀ i < γ.h,
    let y := (List.range i).foldl (fun y i => (mul y.1 y.2, mul y.2 (next i))) start; MulFits y.1 y.2 ∧ MulFits y.2 (next i)
/-- Each value of Round at the centre A fits, no subtraction of naturals goes below zero, and the weights sum to less than 2^112. -/
def RoundFits (A : ℕ) : Prop :=
  let k0 := γ.below A; let s := A - k0 * γ.D; let t : ℤ := 2 * s - γ.D
  let (p, m) := γ.signed (γ.D * t) 5 4 5; let e := (Exp (γ.scale (t.natAbs ^ 2) >>> 6) 4 4).2; let w := mul γ.c0 e
  let cu := min (γ.N - 1 - k0) γ.h; let cd := min (k0 + 1) γ.h
  let Y : ℤ := if cu < γ.h then γ.D - s + cu * γ.D else s + cd * γ.D
  let (Tp, Tm) := γ.signed (2 * Y + 1) 0 0 3; let g1 := mul γ.gam Tm; let g2 := mul (mul γ.gam γ.lam) Tp
  k0 * γ.D ≤ A ∧ k0 + 1 ≤ γ.N ∧ 0 ≤ Y ∧ (∀ X ∈ [(γ.D * t).natAbs, t.natAbs ^ 2, (2 * Y + 1).natAbs], γ.ScaleFits X) ∧
  ExpFits (γ.scale (γ.D * t).natAbs >>> 5) 4 5 True ∧ ExpFits (γ.scale (t.natAbs ^ 2) >>> 6) 4 4 False ∧ ExpFits (γ.scale (2 * Y + 1).natAbs) 0 3 True ∧
  (∀ x ∈ [(γ.c0, e), (w, m), (w, p), (γ.gam, m), (mul γ.gam m, m), (γ.gam, p), (mul γ.gam p, p), (γ.gam, Tm), (mul γ.gam γ.lam, Tp)], MulFits x.1 x.2) ∧
  γ.SideFits Tm g1 g2 (mul w m) (mul (mul γ.gam m) m) cd ∧ γ.SideFits Tm g1 g2 (mul w p) (mul (mul γ.gam p) p) cu ∧ (γ.weights A).sum < 2 ^ 112
end Grid
/-- **The words of Round.** On each grid the constants fit, and so does Round at each centre below q. -/
def Widths : Prop := ∀ ρ ∈ rows, ρ.L ≠ 0 → ρ.grid.ConstantsFit ∧ ∀ A < q, ρ.grid.RoundFits A
end Ogive
