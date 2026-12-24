import Ogive.Statement.Integers
/-! # Nonces on a grid, pads, the shift, and the samplers of the specification

Sections 5 and 9 of specs/ogive.md. Round is that of Rime under two counts on its coarse grid, with coins of 14 bytes. A working value stands for
itself over 2^127. Integers are unbounded, and Statement/Widths says which values fit 128 bits. The half of Exp that a caller does not read can pass this size.
Lemma 3 is that of proofs/ogive-integers.md. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Real
open scoped ENNReal
open Rime (le Strings gaussianSample)
open Rime.Lemmas.Sampler (Blk blk)
open RimeCapped (every roundTo)

/-! ## Fixed point -/
def INV (k : ℕ) : ℕ := 2 ^ 127 / k.factorial
/-- Exp(x, s, n) gives e^y and e^-y for y = 2^s x. -/
def Exp (x s n : ℕ) : ℕ × ℕ :=
  let x2 := mul x x
  let y := (List.range n).foldr (fun k y => (INV (2 * k) + mul y.1 x2, INV (2 * k + 1) + mul y.2 x2)) (INV (2 * n), INV (2 * n + 1))
  let od := mul y.2 x
  ((fun p => mul p p)^[s] (y.1 + od), (fun m => mul m m)^[s] (y.1 - od))

/-! ## Rounding to a grid -/
/-- N points in each turn at the step D, h points on each side of a centre, and the constants c and KAP. -/
structure Grid where (N D h c KAP : ℕ)
namespace Grid
variable (γ : Grid)
/-- gp(k), the place of point k on the integers. One gap in each turn is longer by 1. -/
def point (k : ℤ) : ℤ := k * γ.D + k / γ.N
def scale (X : ℕ) : ℕ := (X * γ.KAP) >>> 28
def gam : ℕ := (Exp (γ.scale (γ.D ^ 2) >>> 4) 5 7).2
def lam : ℕ := (Exp (γ.scale (2 * γ.D)) 0 7).2
def c0 : ℕ := mul (γ.c * 2 ^ 63) (Exp (γ.scale (γ.D ^ 2) >>> 6) 4 7).2
def signed (X : ℤ) (r s n : ℕ) : ℕ × ℕ := let y := Exp (γ.scale X.natAbs >>> r) s n; if X < 0 then y.swap else y
/-- Side: the weights of h points in a row, of which point cx is the first beyond the long gap. -/
def side (Tm g1 g2 w a cx : ℕ) : List ℕ :=
  let start := if cx = 0 then (mul w Tm, mul a γ.lam) else if cx = 1 then (w, mul a Tm) else (w, a)
  let step (y : ℕ × ℕ) (i : ℕ) := (mul y.1 y.2, mul y.2 (if cx = i + 2 then g1 else if cx = i + 1 then g2 else γ.gam))
  (List.range γ.h).map fun i => ((List.range i).foldl step start).1 >>> 15
/-- The number k0 of the point at or below the centre A. -/
def below (A : ℕ) : ℕ := min (A / γ.D) (γ.N - 1)
/-- Lines 1 to 5 of Round: the weights W of the 2 h points around the centre A. -/
def weights (A : ℕ) : List ℕ :=
  let k0 := γ.below A; let s := A - k0 * γ.D; let t : ℤ := 2 * s - γ.D
  let (p, m) := γ.signed (γ.D * t) 5 4 5; let w := mul γ.c0 (Exp (γ.scale (t.natAbs ^ 2) >>> 6) 4 4).2
  let cu := min (γ.N - 1 - k0) γ.h; let cd := min (k0 + 1) γ.h
  let Y : ℤ := if cu < γ.h then γ.D - s + cu * γ.D else s + cd * γ.D
  let (Tp, Tm) := γ.signed (2 * Y + 1) 0 0 3; let g1 := mul γ.gam Tm; let g2 := mul (mul γ.gam γ.lam) Tp
  γ.side Tm g1 g2 (mul w m) (mul (mul γ.gam m) m) cd ++ γ.side Tm g1 g2 (mul w p) (mul (mul γ.gam p) p) cu
/-- Round, on the centre A and the integer U of its coin. -/
def round (A U : ℕ) : Option ℤ :=
  let x := #{i ∈ range (2 * γ.h) | ((γ.weights A).take (i + 1)).sum ≤ U}
  if x = 2 * γ.h then none else some (if x < γ.h then γ.below A - x else γ.below A + 1 + x - γ.h)
end Grid

namespace Row
variable (ρ : Row)
/-- The least h with (h D)² ≥ 144 V, and the grid of a row. -/
def reach : ℕ := ((List.range 64).find? fun h => 144 * ρ.V ≤ (h * ρ.step) ^ 2).getD 64
def grid : Grid := ⟨16 * ρ.L, ρ.step, ρ.reach, ρ.c, 2 ^ 155 / (2 * ρ.V)⟩
/-- The noise gp(k) - u at a place with the centre u, if Round does not fail on the coin. -/
def roundAt (u : Fq) (coin : Rime.B 14) : Option ℤ := (ρ.grid.round u.val (le coin)).map (ρ.grid.point · - u.val)
/-- The bytes of one draw: the words of First, and a coin for each place. -/
def firstTable : Blk := blk (32 * ρ.V) 1
abbrev DrawBytes := (Fin (Lanes.words (4 * 5) ρ.firstTable) → Rime.B 8) × Vec 6 (Rime.B 14)
/-- One draw: First, and then Round at each place. -/
def draw (A : Mat) (b : ρ.DrawBytes) : Option Pair := do
  let y ← Lanes.draw ρ.firstTable 5 b.1
  let x ← every fun p => ρ.roundAt (A.app (modq y) p) (b.2 p)
  pure (y, x)
/-- Nonce on a grid: the first of 1,024 draws that is kept. -/
def gridNonce (A : Mat) (b : Fin 1024 → ρ.DrawBytes) : Option Pair := (List.finRange 1024).findSome? fun r => ρ.draw A (b r)

/-! ## Pads and the shift -/
/-- A pad for the modulus 1,024 or 512: its bytes, read as 768 values of 10 or 9 bits. -/
def plainPad (w : ℕ) (b : Rime.B (96 * w)) : ρ.Half := fun p => (le b / 2 ^ (w * p.val) % 2 ^ w : ℕ)
/-- A pad for L = 22 or 24. The first 384 bytes give the values a. Among the other 1,100 bytes, the first 768 that lie under 242 or 240 give the digits. -/
def digitPad (b : Rime.B 384 × Rime.B 1100) : Option ρ.Half := let kept := (List.ofFn b.2).filter (·.val < 256 / ρ.L * ρ.L)
  if kept.length < 768 then none else some fun p => (ρ.L * (le b.1 / 16 ^ p.val % 16) + (kept.getD p 0).val % ρ.L : ℕ)
/-- The law of a pad on uniform bytes. -/
def padLaw : PMF (Option ρ.Half) :=
  if ρ.L = 0 then (some ∘ ρ.plainPad 10) <$> unif _ else if ρ.L = 32 then (some ∘ ρ.plainPad 9) <$> unif _ else ρ.digitPad <$> unif _
end Row
/-- The shift y⁺: the first 1,280 values that CoeffFromHalfByte accepts among 3,072 half-bytes, the low half of a byte first. -/
def shiftOf (b : Rime.B 1536) : Option (Vec 5 ℤ) := let kept := ((List.ofFn b).flatMap fun x => [x.val % 16, x.val / 16]).filter (· < 9)
  if kept.length < 1280 then none else some fun k => 4 - (kept.getD k 0 : ℕ)

/-! ## The samplers of a row -/
/-- The samplers, for given coins of a nonce. Noise, count and kit serve three signers alone. -/
def Row.drawsOn (ρ : Row) (Coins : Type) [Fintype Coins] [Nonempty Coins] (nonce : Mat → Coins → Option Pair) : Draws where
  piece := ρ.dist.draw <$> unif Strings
  Coins := Coins
  Noise := Noise
  coins := unif _
  nonce := nonce
  noise := uncurry noise <$> unif _
  count := ρ.count
  kit := ρ.kitLaw
  noPad := Option.isNone <$> ρ.padLaw
  noShift := (fun b => (shiftOf b).isNone) <$> unif _
  countable := ⟨inferInstance, inferInstance⟩
/-- The samplers of the specification, on uniform bytes. On cells a nonce is Sample at the variances 32 V and V. -/
def Row.draws (ρ : Row) : Draws :=
  if ρ.L = 0 then ρ.drawsOn Strings fun _ => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) else ρ.drawsOn _ ρ.gridNonce

/-! ## Claims on one row -/
namespace Row
variable (ρ : Row)
/-- Lemma 3 (a): at each centre Round has a divergence of at most 2^-103 from the exact choice, which gives a point at the distance Y the chance
c 2^-64 exp(-Y² / 2V). -/
def Rounds : Prop := ∀ u : Fq, Close (1 / 2 ^ 103) (ρ.roundAt u <$> unif _) (roundTo ρ.step ρ.V ρ.norm u 0)
/-- The noise of a place has a size of at most h D + 1, and the value of a nonce holds the numbers k mod N of its points. -/
def Lands : Prop := ∀ (u : Fq) U k, ρ.grid.round u.val U = some k → |ρ.grid.point k - u.val| ≤ ρ.reach * ρ.step + 1 ∧
  RimeCapped.OnGrid ρ.step (ρ.grid.point k) ∧ (((ρ.grid.point k : ℤ) : Fq).val / ρ.step : ℕ) = k % (16 * ρ.L)
/-- The constant c is its real value rounded down. -/
def Height : Prop := ρ.c = ⌊(1 - 1 / 2 ^ 20) * 2 ^ 64 / ∑' k : ℤ, exp (-(k * ρ.step) ^ 2 / (2 * ρ.V))⌋₊
/-- A pad is uniform unless its bytes run out, which has a chance under 2^-430. -/
def Pads : Prop := ρ.padLaw = unless' ρ.draws.noPad (unif _) ∧ ρ.draws.noPad true ≤ 1 / 2 ^ 430
/-- The shift is uniform on [-4, 4] unless its bytes run out, which has a chance under 2^-180. -/
def Shifts : Prop := shiftOf <$> unif _ = ρ.draws.shift ∧ ρ.draws.noShift true ≤ 1 / 2 ^ 180
end Row
end Ogive
