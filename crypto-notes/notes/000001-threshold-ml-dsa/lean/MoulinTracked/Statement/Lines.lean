import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Moulin.Statement.Nonce
/-! # A nonce from signs shared along lines

Moulin's nonce spends 22 secret signs and bits on each coordinate. Here most secret signs are shared among many
coordinates. A block has one secret sign for each point `(k, y, z)` of a grid, with `y` and `z` modulo a prime `q`. Each
coordinate belongs to a line `k ↦ (k, b + a k, c + a² k)` of the grid. It reads the signs of the points on its line, each
multiplied by a public random sign, and forms a product of two weighted sums. Two lines meet in one point at most. A
Hadamard matrix then mixes the values of all lines, and each result takes one more secret sign, as in Moulin. -/
noncomputable section
namespace MoulinTracked.Lines
open Common Finset Moulin

/-- The parameters of a block. The line `(a; b, c)` with `b, c < q` stands at place `q² a + q b + c` of the list of all lines. -/
structure Profile where
  /-- The prime `q`. -/
  q : ℕ
  /-- The number of points on a line. -/
  length : ℕ
  /-- The number of lines in use. It is the order of the mixer, and one more than a prime that is 3 modulo 4. -/
  lines : ℕ
  /-- The lines in use are numbered in the order of the list, but `skip.2` lines are left out from place `skip.1` on. -/
  skip : ℕ × ℕ
  /-- The weights of the points `4, 5, ..` of a line, by the line's number, as pairs of a weight and its repeats. -/
  runs : ℕ → List (ℤ × ℕ)
  /-- The weight of the line's own sign in the second sum. -/
  own : ℤ
  /-- The number of attempts that a block serves, with 2,816 coordinates each. -/
  attempts : ℕ
  q_ne : q ≠ 0
  fits : 2816 * attempts ≤ lines

namespace Profile
variable (P : Profile)
instance : NeZero P.q := ⟨P.q_ne⟩
abbrev Point := Fin P.length × Fin P.q × Fin P.q
abbrev Line := Fin P.lines
/-- The public signs of a block, one for each line and each point on it. -/
abbrev Public := P.Line → Fin P.length → Bool
/-- The secret signs of a block: one for each point, two of each line's own, and the last sign of each coordinate. -/
abbrev Secret := (P.Point → Bool) × (P.Line → Bool) × (P.Line → Bool) × (P.Line → Bool)

/-- Point `k` of line number `l`. -/
def point (l : P.Line) (k : Fin P.length) : P.Point :=
  let m := if l < P.skip.1 then l.val else l + P.skip.2
  let a := m / P.q ^ 2; let b := m % P.q ^ 2 / P.q; let c := m % P.q ^ 2 % P.q
  (k, .ofNat _ (b + a * k), .ofNat _ (c + a ^ 2 * k))
/-- The weight of point `k ≥ 4` of line number `l`. -/
def weight (l : P.Line) (k : ℕ) : ℤ := ((P.runs l).flatMap fun r => List.replicate r.2 r.1).getD (k - 4) 0
/-- Paley's Hadamard matrix, from the Legendre symbol modulo the prime `lines - 1`. -/
def mixer (i j : P.Line) : ℤ :=
  if i = j ∨ i.val = 0 then 1 else if j.val = 0 then -1 else jacobiSym ((j : ℤ) - i) (P.lines - 1)

variable {P} (A : P.Public) (s : P.Secret)
/-- What line `l` reads at its point `k`: the secret sign of the point times the public sign. -/
def read (l : P.Line) (k : Fin P.length) : ℤ := sign (A l k) * sign (s.1 (P.point l k))
/-- The value of a line. The first sum reads the points 0 to 3 and the second the others. Both sums are even in the
profiles below, so the halves are exact. -/
def value (l : P.Line) : ℤ :=
  (40 * sign (s.2.1 l) + ∑ k : Fin P.length with k.val < 4, read A s l k) / 2 *
    ((P.own * sign (s.2.2.1 l) + ∑ k : Fin P.length with 4 ≤ k.val, P.weight l k * read A s l k) / 2)
/-- The coordinates of a block. -/
def mixed (v : P.Line) : ℤ := sign (s.2.2.2 v) * ∑ l, P.mixer v l * value A s l
/-- The nonce `x` of attempt `j` of a block, shaped like a key `(s₁, s₂)`. -/
def nonce (j : Fin P.attempts) : Pair :=
  (fun k => mixed A s ⟨2816 * j + k, by have := P.fits; omega⟩,
    fun k => mixed A s ⟨2816 * j + 1280 + k, by have := P.fits; omega⟩)
end Profile

/-- 18 directions modulo 193. A block has 3,613,153 points and serves 238 attempts, which makes 8.4 secret signs for
each coordinate. -/
abbrev p18 : Profile where
  q := 193
  length := 97
  lines := 670400
  skip := (446906, 82)
  runs l := if l < 422512 then [(8, 80), (12, 2), (11, 8), (12, 1), (7, 2)]
    else if l < 445897 then [(8, 11), (6, 5), (4, 4), (0, 1), (9, 70), (0, 2)]
    else [(8, 60), (7, 2), (4, 3), (10, 26), (4, 2)]
  own := 22
  attempts := 238
  q_ne := by decide
  fits := by decide
/-- 35 directions modulo 139. A block has 1,796,853 points and serves 240 attempts, which makes 5.7 secret signs for
each coordinate. -/
abbrev p35 : Profile where
  q := 139
  length := 93
  lines := 675840
  skip := (424667, 395)
  runs l := if l < 407345 then [(7, 6), (8, 68), (9, 12), (11, 3)] else [(11, 1), (10, 8), (8, 76), (7, 4)]
  own := 21
  attempts := 240
  q_ne := by decide
  fits := by decide
end MoulinTracked.Lines
