import Refine.Ogive.Statement.Halves
/-! # Pieces, the key check, nonces and the score (sections 4 to 6) -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)
open AllLive (wt shift)
open Rime.Lemmas.Sampler (blk)

/-! ## Pieces and the key check -/
/-- Piece, with one draw. -/
def piece (φ : Fns) (τ : Terms) (seed sid : Bytes) (U : ℕ) : Option Pair :=
  let X : Rime.Strings := fun i =>
    φ.block (φ.H τ.form "piece/key" [seed, sid, le 2 U] 32) PIECE i (φ.H τ.form "piece" [sid, le 2 U, [0]])
  if τ.row.vp1 = 0 then Rime.stockPiece X else Rime.gaussianSample (τ.row.vp1, 256) (τ.row.vp2, 256) X
/-- Coefficient d of the sum of x_l x_l* over the polynomials of a vector. -/
def selfProduct {n : ℕ} (v : Vec n ℤ) (d : Fin 256) : ℤ :=
  ∑ l : Fin n, Rime.times (fun k => v (finProdFinEquiv (l, k))) (Rime.conj fun k => v (finProdFinEquiv (l, k))) d
/-- Passes(x). -/
def Row.Passes (ρ : Row) (x : Pair) : Prop :=
  let a (d : Fin 256) := selfProduct x.1 d + 32 * selfProduct x.2 d
  let room : ℤ := 288 * ρ.bnd ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * a 0
  0 ≤ room ∧ 4 * 1250 * 10 ^ 16 * ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, a d ^ 2 ≤ room ^ 2

/-! ## Fixed point and rounding to a grid, as in section 4 of specs/rime-capped.md -/
def ONE : ℕ := 2 ^ 127
def mul (a b : ℕ) : ℕ :=
  2 * (a / 2 ^ 64) * (b / 2 ^ 64) + (a / 2 ^ 64 * (b % 2 ^ 64)) >>> 63 + (a % 2 ^ 64 * (b / 2 ^ 64)) >>> 63
def INV (k : ℕ) : ℕ := ONE / k.factorial
def exp (x s n : ℕ) : ℕ × ℕ :=
  let x2 := mul x x
  let y := (List.range n).foldr (fun k y => (INV (2 * k) + mul y.1 x2, INV (2 * k + 1) + mul y.2 x2)) (INV (2 * n), INV (2 * n + 1))
  let od := mul y.2 x
  ((fun p => mul p p)^[s] (y.1 + od), (fun m => mul m m)^[s] (y.1 - od))
namespace Row
variable (ρ : Row)
/-- The step D, the number h of points on a side, the constant c of the table, and KAP. The number of points is m. -/
def D : ℕ := 523776 / ρ.L
def side : ℕ := if ρ.n = 0 then 8 else 9
def c : ℕ := if ρ.V = 133300000 then 10431884462742158593 else if ρ.V = 126800000 then 10695208508771563893
  else if ρ.V = 222800000 then 11728001769879543431 else 11079237579241571114
def scale (X : ℕ) : ℕ := (X * (2 ^ 155 / (2 * ρ.V))) >>> 28
def gam : ℕ := (exp (ρ.scale (ρ.D ^ 2) >>> 4) 5 7).2
def lam : ℕ := (exp (ρ.scale (2 * ρ.D)) 0 7).2
def c0 : ℕ := mul (ρ.c * 2 ^ 63) (exp (ρ.scale (ρ.D ^ 2) >>> 6) 4 7).2
def signed (X : ℤ) : ℕ × ℕ := let y := exp (ρ.scale X.natAbs >>> 5) 4 5; if X < 0 then y.swap else y
/-- Side: the weights of h points in a row, of which point cx is the first beyond the long gap. -/
def weights (Tm g1 g2 w a cx : ℕ) : List ℕ :=
  let start := if cx = 0 then (mul w Tm, mul a ρ.lam) else if cx = 1 then (mul w ONE, mul a Tm) else (mul w ONE, mul a ONE)
  let step (y : ℕ × ℕ) (i : ℕ) := (mul y.1 y.2, mul y.2 (if cx = i + 2 then g1 else if cx = i + 1 then g2 else ρ.gam))
  upTo ρ.side fun i => ((List.range i).foldl step start).1 >>> 15
/-- Round, on the centre A and the integer U of fourteen bytes. -/
def round (A U : ℕ) : Option ℤ :=
  let h := ρ.side; let k0 := min (A / ρ.D) (ρ.m - 1); let s := A - k0 * ρ.D; let t : ℤ := 2 * s - ρ.D
  let (p, m) := ρ.signed (ρ.D * t); let w := mul ρ.c0 (exp (ρ.scale (t.natAbs ^ 2) >>> 6) 4 4).2
  let cu := min (ρ.m - 1 - k0) h; let cd := min (k0 + 1) h
  let Y := if cu < h then ρ.D + cu * ρ.D - s else s + cd * ρ.D
  let (Tp, Tm) := exp (ρ.scale (2 * Y + 1)) 0 3; let g1 := mul ρ.gam Tm; let g2 := mul (mul ρ.gam ρ.lam) Tp
  let W := ρ.weights Tm g1 g2 (mul w m) (mul (mul ρ.gam m) m) cd ++ ρ.weights Tm g1 g2 (mul w p) (mul (mul ρ.gam p) p) cu
  let x := #{i ∈ range (2 * h) | (W.take (i + 1)).sum ≤ U}
  if x = 2 * h then none else some (if x < h then k0 - x else k0 + 1 + x - h)
/-- gp(k). -/
def point (k : ℤ) : ℤ := k * ρ.D + k / ρ.m
end Row

/-! ## Nonces -/
/-- First and Four: l polynomials of variance v from the words of b. Bit i of word x is bit x of string i, and the rule on 4 l
lanes is that of Refine.Gauss. -/
def planes (v l : ℕ) (b : Bytes) : Option (ℕ → ℤ) :=
  let X (i x : ℕ) : Bool := decide (x < Gauss.words (v, 1) l) && (num b (8 * x) 8).testBit i
  if Gauss.fails l 0 X (blk v 1) (blk v 1) then none else some fun p => Gauss.first l 0 X (blk v 1) (p / 256) (p % 256)
/-- A nonce, and its value w by place, which is 0 past 1,536 places. -/
structure Nonce where (y : Pair) (w : ℕ → ℕ)
section
variable (φ : Fns) (ρ : Row) (A : Mat) (G : Link) (toss : Bytes) (j : ℕ)
def onCells : Option Nonce :=
  (Rime.gaussianSample (32 * ρ.V, 1) (ρ.V, 1) fun m => fix 136 (read (G.flow φ "nonce" [toss, le 2 j]) (136 * m.val) 136)).map
    fun y => ⟨y, entry (image A y)⟩
/-- Draw number r on a grid. -/
def onGrid (r : ℕ) : Option Nonce := do
  let y ← planes (32 * ρ.V) 5 (G.H φ "first" [toss, le 2 j, le 2 r] (8 * Gauss.words (32 * ρ.V, 1) 5))
  let u := entry (A.app (modq fun p => y p.val))
  let k ← (List.range 1536).mapM fun p =>
    ρ.round (u p) (num (G.H φ "round" [toss, le 2 j, le 2 r, le 1 (p / 256)] 3584) (14 * (p % 256)) 14)
  pure ⟨(fun p => y p.val, fun p => ρ.point k[p.val]! - u p.val), fun p => (k[p]! % ρ.m).toNat⟩
/-- Nonce(G, toss, j). -/
def nonce : Option Nonce := if ρ.L = 0 then onCells φ ρ A G toss j else (List.range 1024).findSome? (onGrid φ ρ A G toss j)

/-! ## The score -/
structure Noise where (g1 g2 : ℤ) (k : ℕ) deriving Inhabited
/-- Noise(G, toss, j). -/
def noise : Option Noise :=
  (planes (2 ^ 31) 1 (G.H φ "score-pad" [toss, le 2 j] 5320)).map fun x =>
    ⟨x 0 + 2 ^ 14 * x 1 + 2 ^ 28 * x 2 + 2 ^ 42 * x 3, x 4 + 2 ^ 14 * x 5 + 2 ^ 28 * x 6 + 2 ^ 42 * x 7,
      number (G.H φ "dither" [toss, le 2 j] 8)⟩
end
def RL : ℕ := 245461841629398282873184673143046618760
def RS : ℕ := 177063290163490348481642059157802705261
namespace Row
variable (ρ : Row)
def KAP : ℕ := if ρ.g = 4 then 7532793738471517003159606440586690994 else 15399092747990707263439768495925312656
def C0 : ℕ := (RL >>> 2 / (6 * 10 ^ 8) * (2 * 10 ^ 5 * ρ.level + 3 * ρ.bnd ^ 2)) >>> 60
def K1 : ℕ := RL >>> 14 / (96 * ρ.V)
def M0 : ℕ := 288 * ρ.V * ρ.bnd ^ 2
def K2 : ℕ := RS / (225 * 10 ^ 6 * ρ.V)
/-- Total(P, S, g2, k). -/
def total (P S g2 : ℤ) (k : ℕ) : ℤ :=
  let T := Int.sqrt ((ρ.M0 - 10 ^ 8 * S) * ρ.K2 - 2 ^ 118)
  let z := mul (2 ^ 63 * k) ρ.KAP
  let p := (List.range' 1 19).foldr (fun m p => RL / m - mul p z) (RL / 20)
  ρ.C0 + P * ρ.K1 / 2 ^ 48 - T * g2 / 2 ^ 59 + (mul p z >>> 62 : ℕ)
/-- Count, for the nonce y, the challenge c and the integer share X. -/
def count (y : Pair) (c : Rime.Challenge) (X : Pair) (e : Noise) : ℤ :=
  (ρ.total (wt y (shift c X)) (wt (shift c X) (shift c X)) e.g2 e.k - e.g1) / 2 ^ (65 - ρ.g)
end Row
end Refine.Ogive
