import Refine.RimeCapped.Statement.World
/-! # Samplers (section 4) -/
noncomputable section
namespace Refine.RimeCapped
open Classical Finset Rust Fips204
open Rime.Lemmas.Sampler (blk)

/-! ## Fixed point -/
def ONE : ℕ := 2 ^ 127
def mul (a b : ℕ) : ℕ :=
  2 * (a / 2 ^ 64) * (b / 2 ^ 64) + (a / 2 ^ 64 * (b % 2 ^ 64)) >>> 63 + (a % 2 ^ 64 * (b / 2 ^ 64)) >>> 63
def INV (k : ℕ) : ℕ := ONE / k.factorial
def exp (x s n : ℕ) : ℕ × ℕ :=
  let x2 := mul x x
  let y := (List.range n).foldr (fun k y => (INV (2 * k) + mul y.1 x2, INV (2 * k + 1) + mul y.2 x2)) (INV (2 * n), INV (2 * n + 1))
  let od := mul y.2 x
  ((fun p => mul p p)^[s] (y.1 + od), (fun m => mul m m)^[s] (y.1 - od))

/-! ## Rounding to a grid -/
structure Grid where (N D e h c KAP sh : ℕ)
def Row.coarse (ρ : Row) : Grid := ⟨16 * ρ.L, ρ.dA, 1, ρ.hA, ρ.cA, ρ.bA * 2 ^ 113, 27⟩
def Row.fine (ρ : Row) : Grid := ⟨16 * ρ.L * ρ.L', ρ.bB * ρ.dB, ρ.bB, ρ.hB, ρ.cB, 2 ^ 141 / (ρ.bB - ρ.bA), 55⟩
namespace Grid
variable (g : Grid)
def scale (X : ℕ) : ℕ := (X * g.KAP) >>> g.sh
def gam : ℕ := (exp (g.scale (g.D ^ 2) >>> 4) 5 7).2
def lam : ℕ := (exp (g.scale (2 * g.e * g.D)) 0 7).2
def c0 : ℕ := mul (g.c * 2 ^ 63) (exp (g.scale (g.D ^ 2) >>> 6) 4 7).2
def signed (X : ℤ) (r s n : ℕ) : ℕ × ℕ := let y := exp (g.scale X.natAbs >>> r) s n; if X < 0 then y.swap else y
/-- The weights of h points in a row, of which point cx is the first beyond the long gap. -/
def side (Tm g1 g2 w a cx : ℕ) : List ℕ :=
  let start := if cx = 0 then (mul w Tm, mul a g.lam) else if cx = 1 then (w, mul a Tm) else (w, a)
  let step (y : ℕ × ℕ) (i : ℕ) := (mul y.1 y.2, mul y.2 (if cx = i + 2 then g1 else if cx = i + 1 then g2 else g.gam))
  (List.range g.h).map fun i => ((List.range i).foldl step start).1 >>> 31
/-- Round, on the centre A and the integer U of twelve bytes. -/
def round (A U : ℕ) : Option ℤ :=
  let k0 := min (A / g.D) (g.N - 1); let s := A - k0 * g.D; let t : ℤ := 2 * s - g.D
  let (p, m) := g.signed (g.D * t) 5 4 5; let w := mul g.c0 (exp (g.scale (t.natAbs ^ 2) >>> 6) 4 4).2
  let cu := min (g.N - 1 - k0) g.h; let cd := min (k0 + 1) g.h
  let Y : ℤ := if cu < g.h then g.D - s + cu * g.D else s + cd * g.D
  let (Tp, Tm) := g.signed (g.e * (2 * Y + g.e)) 0 0 3; let g1 := mul g.gam Tm; let g2 := mul (mul g.gam g.lam) Tp
  let W := g.side Tm g1 g2 (mul w m) (mul (mul g.gam m) m) cd ++ g.side Tm g1 g2 (mul w p) (mul (mul g.gam p) p) cu
  let x := #{i ∈ range (2 * g.h) | (W.take (i + 1)).sum ≤ U}
  if x = 2 * g.h then none else some (if x < g.h then k0 - x else k0 + 1 + x - g.h)
end Grid

/-! ## Nonces -/
abbrev Matrix := Vector (Vector Rq 5) 6
/-- A v mod q, on the first five polynomials of v, for A as ExpandA gives it. -/
def Matrix.times (A : Matrix) (v : ℕ → ℤ) : Vector Rq 6 := (matrixVectorNTT A ((modq (polys 5 v)).map ntt)).map intt
namespace Row
variable (ρ : Row)
/-- The words that First reads. Bit i of word x is bit x of string i, and the rule on 20 lanes is that of Refine.Gauss. -/
def words : ℕ := Gauss.words (2 ^ 40, ρ.b1) 5
def First (b : Bytes) : Option (ℕ → ℤ) :=
  let X (i x : ℕ) : Bool := decide (x < ρ.words) && (num b (8 * x) 8).testBit i; let B := blk (2 ^ 40) ρ.b1
  if Gauss.fails 5 0 X B B then none else some fun p => Gauss.first 5 0 X B (p / 256) (p % 256)
def gA (k : ℤ) : ℤ := k * ρ.dA + k / (16 * ρ.L)
def gB (k : ℤ) : ℤ := k * ρ.dB + k / (16 * ρ.L * ρ.L')
/-- One place of Finer: the difference r and the new noise. -/
def finerAt (k n : ℤ) (U : ℕ) : Option (ℤ × ℤ) :=
  let u := ρ.gA k - n; let A := ρ.bB * u + ρ.bA * n; let o : ℤ := if A < 0 then -1 else if ρ.bB * q ≤ A then 1 else 0
  (ρ.fine.round (A - o * ρ.bB * q).toNat U).map fun k' => let k' := k' + 16 * ρ.L * ρ.L' * o; (k' - ρ.L' * k, ρ.gB k' - u)
end Row
structure Nonce where (y k n : ℕ → ℤ) deriving Inhabited
variable (φ : Fns) (ρ : Row) (A : Matrix) (tk : Bytes) (j : ℕ)
/-- Draw number r of Nonce. -/
def draw (r : ℕ) : Option Nonce := do
  let y ← ρ.First (φ.stream tk 1 j r 0 (8 * ρ.words)); let u := entries (A.times y)
  let k ← every 1536 fun p => ρ.coarse.round (u p) (num (φ.stream tk 2 j r (p / 256) 3072) (12 * (p % 256)) 12)
  pure ⟨y, k, fun p => ρ.gA (k p) - u p⟩
def nonce : Option Nonce := (List.range 1024).findSome? (draw φ ρ A tk j)
/-- Finer on the places I: the differences r by the number of the place in I, and the noise, if no Round fails. -/
def finer (x : Nonce) (I : List ℕ) : Option ((ℕ → ℤ) × (ℕ → ℤ)) := do
  let y ← every I.length fun i => ρ.finerAt (x.k I[i]!) (x.n I[i]!) (num (φ.stream tk 3 j 0 0 (72 * ρ.m)) (12 * i) 12)
  pure (fun i => (y i).1, fun p => if p ∈ I then (y (I.idxOf p)).2 else x.n p)
end Refine.RimeCapped
