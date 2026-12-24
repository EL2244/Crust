import Glaze.Committees.Statement.Core
import Ogive.Statement.Grid
/-! # The rows of Table 2, the samplers, Lemma 4 and the figures

Table 2 and Lemma 4 are those of proofs/glaze-committees.md. The samplers are Rime's Sample and Piece on uniform strings. No program for the score is modelled
here. The claims hold for each function that errs by at most
2^7 units, and they say nothing on how such a function is computed. The cuts and upper tails are the fields `cut` and `top` of `rows` below. -/
noncomputable section
namespace Glaze.Committees
open Classical Finset Function Common Real Ogive
open Ogive.Three (Errors)
open Rime (Strings gaussianSample Challenge)
open Rime.Constants (vector ec)
open AllLive (wt shift Filter)

/-! ## The rows -/
/-- A row for N parties with its test, the bits lost as printed (in tenths), and a bound on them in thousandths. No claim reads N but the two on floors and the witness Met, since a win
needs all shares to pass the key check of the row. -/
structure Line where (N : ℕ) (ρ : Row) (chain W α : ℕ) (low high cut top : ℤ) (printed lost : ℕ)
def Line.test (r : Line) : Test := ⟨⟨r.α, r.low, r.high, r.cut, r.top⟩, r.chain, r.W⟩
/-- A line from N, the pieces, hid, V / 10^5, 10^4 B, 10^3 Λ, the range, n_c, W, the bits of the circle and the order, and then the cut, the upper tail and the bits lost. -/
def line (N : ℕ) (dist : Rime.PieceDist) (hid V bnd level : ℕ) (low high : ℤ) (chain W bits α : ℕ) (cut top : ℤ) (printed lost : ℕ) : Line :=
  ⟨N, ⟨dist, 10 ^ 5 * V, hid, 0, 0, 5, bits, 0, bnd, level, 0, 0, 0, 0, 0⟩, chain, W, α, low, high, cut, top, printed, lost⟩
def rows : List Line := [
  line 3 .uniform 20500 1364 761 1208 (-44) 157 13 256 9 152 (-45) 119 20 1961,
  line 5 .uniform 20500 1364 855 1357 (-50) 176 13 240 9 136 (-50) 134 21 2106,
  line 7 .uniform 20500 1364 938 1488 (-54) 193 13 223 9 128 (-55) 147 22 2247,
  line 10 .uniform 20750 1398 1038 1646 (-60) 213 13 203 9 112 (-60) 163 24 2442,
  line 13 .uniform 21000 1433 1125 1784 (-65) 231 16 256 10 104 (-65) 176 26 2570,
  line 25 .uniform 22000 1576 1386 2196 (-80) 285 17 256 10 88 (-80) 217 30 3005,
  line 3 (.gauss 13994 571) 20000 1296 552 878 (-32) 114 12 256 9 208 (-33) 87 16 1602,
  line 5 (.gauss 13994 571) 20250 1330 608 967 (-36) 125 12 256 9 192 (-36) 96 17 1655,
  line 10 (.gauss 13994 571) 20500 1364 730 1159 (-43) 150 13 256 9 160 (-43) 115 19 1898,
  line 25 (.gauss 13994 571) 20750 1398 1013 1607 (-59) 208 13 208 9 120 (-59) 159 24 2388]

/-! ## The samplers -/
/-- Both pad values, from the first eight outputs of one call of Sample at the variances 2^31 and 1, and the 64 bits of the dither. -/
def noise (X : Strings) (d : Rime.B 8) : Option Noise := (gaussianSample (2 ^ 31, 1) (1, 1) X).map fun x =>
  (x.1 0 + 2 ^ 14 * x.1 1 + 2 ^ 28 * x.1 2 + 2 ^ 42 * x.1 3, x.1 4 + 2 ^ 14 * x.1 5 + 2 ^ 28 * x.1 6 + 2 ^ 42 * x.1 7, Rime.le d)
/-- A program for all terms of the count but the first pad value. It reads the second pad value, the dither, the nonce, the challenge and 3 x_G. -/
abbrev Program := ℤ → ℕ → Pair → Challenge → Pair → ℤ
/-- It lies within 2^7 units of the exact value on all inputs that occur. -/
def Program.Within (T : Program) (ρ : Row) : Prop := ∀ X d ξ Y y o x, noise X d = some ξ → gaussianSample (32 * ρ.V, 1) (ρ.V, 1) Y = some y →
  Filter (sampleInBall o) → ρ.Passes x → let v := shift (sampleInBall o) x
    |T ξ.2.1 ξ.2.2 y (sampleInBall o) x - ρ.exactTotal (wt y v) (wt v v) ξ.2.1 (ξ.2.2 / 2 ^ 64)| ≤ 2 ^ 7
/-- The samplers of a line, with the count (x' - g') >> 60 and the number of the circuit. -/
def Line.draws (r : Line) (T : Program) : Draws :=
  { r.ρ.drawsOn Strings fun _ => gaussianSample (32 * r.ρ.V, 1) (r.ρ.V, 1) with
    noise := uncurry Committees.noise <$> unif _, count ξ y c x := (T ξ.2.1 ξ.2.2 y c x - ξ.1) >>> (60 : ℕ), kit := numberLaw r.ρ r.test }
/-- The divergences of Lemma 4: 2,816 values and one condition for a piece or a nonce, and the rest of its bracket for a count. -/
def errors : Errors := ⟨vector, vector, 8 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 86 + 1 / 2 ^ 90, 2 ^ (-76.3 : ℝ)⟩
/-- Λ_s as printed, with the price of masks. -/
def printedLoss (Qa Qs : ℕ) : ℝ :=
  (3 * Qa + 1) * (2824 * 2 ^ (-92.43 : ℝ) + 2 * 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 86 + 1 / 2 ^ 90) + 36 * Qs * 640 * 2 ^ (-105.1 : ℝ)
/-- The setting has the line r, its samplers on a program that keeps the error, and at most 2^70 attempts. -/
def At (Γ : Setting) (r : Line) : Prop := Γ.ρ = r.ρ ∧ (∃ T : Program, T.Within r.ρ ∧ Γ.D = r.draws T) ∧ Γ.Qa ≤ 2 ^ 70

/-! ## The claims -/
/-- **The rows meet the conditions,** and the bound on the bits lost rounds to the printed figure. -/
def RowsFit : Prop := ∀ r ∈ rows, Fit r.ρ r.test ∧ 100 * r.printed ≤ r.lost + 50 ∧ r.lost < 100 * r.printed + 50
/-- **Lemma 4 on the samplers.** They meet the premise on draws, and their Λs is at most the printed one, which is under 0.002 at the caps. -/
def Sampled : Prop := (∀ r ∈ rows, ∀ Γ, At Γ r → Near Γ r.test errors ∧ Three.Λs Γ errors ≤ printedLoss Γ.Qa 0) ∧
  ∀ Qa ≤ 2 ^ 70, ∀ Qs ≤ 2 ^ 64, printedLoss Qa Qs < 0.002
/-- The floor that no hash count drives: 2^-125.2 at 3 of 5 on stock pieces, and 2^-124.7 on all rows. -/
def Line.floor (r : Line) : ℝ := if r.N = 5 ∧ r.ρ.dist = .uniform then 2 ^ (-125.2 : ℝ) else 2 ^ (-124.7 : ℝ)
/-- **The figures under Theorem 1.** With the printed Λ_s at its bound of 0.002, ε_cut and ε₃ give at most the floor after the powers, and a level x of 2^-204 or more
gives at most x times 2 to the bits lost. -/
def Figures : Prop := ∀ r ∈ rows, ∀ Qa : ℕ, Qa ≤ 2 ^ 70 →
  let F : ℝ := ((1 + errors.kit) * ec ^ 6) ^ Qa * (1 + 1.21 * (1.01 * r.ρ.omega r.α r.cut)) ^ (Qa / r.α : ℝ)
  exp 0.002 * (4 * Qa / 2 ^ 200 + F * (ec ^ (2 * Qa) * (Qa / 2 ^ 197)) ^ (1 - 1 / r.α : ℝ)) ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ r.floor ∧
    ∀ x : ℝ, 1 / 2 ^ 204 ≤ x → exp 0.002 * (F * (ec ^ (2 * Qa) * x) ^ (1 - 1 / r.α : ℝ)) ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ 2 ^ (r.lost / 1000 : ℝ) * x
/-- **The core in numbers.** Take a row with its samplers, at most 2^256 calls of the hash, and a level x of 2^-204 or more for the sum of both advantages. Then a win of the core
has a chance of at most 2^-218, plus the floor, plus x times 2 to the bits lost. On Gaussian pieces MLWE is taken at the law of a piece.
The cap on calls and the floor are those of the core alone: ε_pool, which is left out, holds Q_h 2^-250 and passes the floor near 2^125 calls. The level 2^-204
is the estimate of proofs/glaze-committees.md for a stock key in gates. There the bound is the floor, which is not scaled down for fewer attempts, and the bits
lost show only above about 2^-128. The cap does not bound x. At a search among challenges, with little work beside its calls, x passes 2^-204 by 2^24 calls, and the last term passes the floor by 2^102 and is 1 or more with 2^227 (Witness/Search). The setting may have any N. -/
def InNumbers : Prop := ∀ r ∈ rows, ∀ Γ, At Γ r → ∀ B : Caller Γ, (∀ a, Law.Calls Call.isHash (B a) (2 ^ 256)) →
  ∀ x : ℝ, 1 / 2 ^ 204 ≤ x → keyTerm r.test B + targetTerm r.test B ≤ x →
    (game r.test (sampled Γ)).chance B ≤ 1 / 2 ^ 218 + r.floor + 2 ^ (r.lost / 1000 : ℝ) * x
end Glaze.Committees
