import Ogive.Statement.Grid
import Ogive.Statement.Three.Bound
import Ogive.Statement.Pairs.Bound
/-! # The rows, the errors of the integer programs, and both theorems in numbers

Section 3 of specs/ogive.md. Lemmas 1 to 3 are those of proofs/ogive-integers.md, and Lemma 5 and both theorems are those of proofs/ogive.md.
The samplers are the programs of Statement/Integers and Statement/Grid on uniform bytes. No table prints the cuts and upper tails. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Real
open Rime.Constants (vector ec)

/-! ## The rows -/
namespace Three
/-- A row for N parties, with the order α, the range, the cut and the upper tail of the proof, and the bits lost in hundredths. The bounds hold for any
number of parties in the setting, since a win needs all shares to pass the key check of the row. Only Vectors reads N. -/
structure Line where (N : ℕ) (ρ : Row) (α : ℕ) (low high cut top : ℤ) (lost : ℕ)
def Line.choice (r : Line) : Choice := ⟨r.α, r.low, r.high, r.cut, r.top⟩
/-- A line from N, the pieces, V / 10^5, hid, L, c, g, bits, a, bnd and level, and then the choices. -/
def line (N : ℕ) (dist : Rime.PieceDist) (V hid L c g bits a bnd level α : ℕ) (low high cut top : ℤ) (lost : ℕ) : Line :=
  ⟨N, ⟨dist, 10 ^ 5 * V, hid, L, c, g, bits, a, bnd, level, 0, 0, 0, 0, 0⟩, α, low, high, cut, top, lost⟩
/-- The rows 1 to 12 of the specification. -/
def rows : List Line := [
  line 3 .uniform 1296 20000 0 0 3 6 2 781 1303 144 (-12) 42 (-12) 32 203,
  line 4 .uniform 1296 20000 0 0 3 6 2 832 1381 136 (-13) 45 (-12) 34 211,
  line 5 .uniform 1296 20000 0 0 3 6 2 877 1450 128 (-13) 47 (-13) 36 220,
  line 3 (.gauss 13994 571) 1230 19500 0 0 4 7 2 566 919 200 (-17) 60 (-17) 45 164,
  line 4 (.gauss 13994 571) 1296 20000 0 0 3 6 2 585 1005 184 (-9) 32 (-9) 24 169,
  line 5 (.gauss 13994 571) 1296 20000 0 0 3 6 2 616 1052 176 (-10) 34 (-9) 26 174,
  line 3 .uniform 1333 20000 32 10431884462742158593 3 6 2 769 1284 144 (-12) 42 (-12) 31 204,
  line 4 .uniform 1333 20000 32 10431884462742158593 3 6 2 820 1362 136 (-12) 44 (-12) 33 212,
  line 5 .uniform 1333 20000 32 10431884462742158593 3 6 2 864 1430 128 (-13) 46 (-13) 35 219,
  line 3 (.gauss 13994 571) 1268 19500 32 10695208508771563893 4 7 2 558 907 200 (-17) 59 (-17) 45 161,
  line 4 (.gauss 13994 571) 1268 19500 32 10695208508771563893 3 6 2 592 1015 184 (-9) 33 (-9) 25 173,
  line 5 (.gauss 13994 571) 1268 19500 32 10695208508771563893 3 6 2 623 1062 176 (-10) 34 (-9) 26 177]
/-- The rows of Table 1 of proofs/ogive.md for more than five parties. That table rounds the bits lost to tenths. No program for the score is proved on them in Lean,
so no bound in numbers reads them. -/
def wider : List Line := [
  line 7 .uniform 1296 20000 0 0 3 7 2 963 1582 120 (-14) 51 (-14) 39 237,
  line 10 .uniform 1296 20000 0 0 3 7 2 1079 1761 104 (-16) 57 (-16) 43 257,
  line 13 .uniform 1296 20000 0 0 3 7 3 1183 1922 96 (-18) 62 (-18) 47 274,
  line 7 (.gauss 13994 571) 1296 20000 0 0 3 6 2 673 1138 160 (-10) 37 (-10) 28 187,
  line 10 (.gauss 13994 571) 1296 20000 0 0 3 6 2 749 1254 152 (-11) 41 (-11) 31 200,
  line 13 (.gauss 13994 571) 1296 20000 0 0 3 6 2 819 1361 136 (-12) 44 (-12) 33 210]
end Three
/-- The rows 1 to 16. -/
def rows : List Row := Three.rows.map (·.ρ) ++ Pairs.rows.map (·.1)

/-! ## The errors -/
/-- The divergence of a nonce: that of Sample on cells, and Δ* of Table 2 of proofs/ogive-integers.md on the four grids. -/
def Row.nonceError (ρ : Row) : ℝ := if ρ.L = 0 then vector else
  (if ρ.L = 22 then 19151 else if ρ.L = 24 then 3858 else if ρ.V = 133300000 then 1976 else 2434) * 2 ^ (-92.43 : ℝ)
/-- The divergences of a piece, a nonce and a count, and the excess ε_E. -/
def Row.errors (ρ : Row) : Three.Errors :=
  ⟨vector, ρ.nonceError, 8 * 2 ^ (-92.43 : ℝ) + 1 / 2 ^ 137 + 1 / 2 ^ 92 + 1 / 2 ^ 90, 2 ^ (-77.9 : ℝ)⟩
/-- The setting has the row ρ and its samplers. -/
def Setting.At (Γ : Setting) (ρ : Row) : Prop := Γ.ρ = ρ ∧ Γ.D = ρ.draws

/-! ## The programs -/
/-- **Lemma 1 (the program of the score).** -/
def Program : Prop := ∀ r ∈ Three.rows, ∀ ξ y c X, r.ρ.Inputs ξ y c X → r.ρ.Fits ξ y c X ∧ r.ρ.Errs ξ y c X
/-- **The number of a kit.** Its masses are at most 1 + 2^-77.9 times those of E°. -/
def Excess : Prop := ∀ r ∈ Three.rows ++ Three.wider, ∀ k, r.ρ.kitLaw k ≤ .ofReal ((1 + 2 ^ (-77.9 : ℝ)) * r.ρ.idealKit k)
/-- **Lemma 2 (the count).** The count of the program lies near the exact count, and the number of a kit near E°. -/
def Scored : Prop := ∀ r ∈ Three.rows, r.ρ.draws.Scores r.ρ r.ρ.errors.count r.ρ.errors.kit
/-- **The grids.** Each row has cells or meets the premise of Lemma 5. On a grid c follows its rule, h is 9 or 8, and Round meets Lemma 3 (a). Its points lie
on the grid, within h D + 1 of the centre. -/
def Grids : Prop := ∀ ρ ∈ rows, ρ.Gridded ∧ (ρ.L ≠ 0 → ρ.Height ∧ ρ.reach = (if ρ.L = 32 then 9 else 8) ∧ ρ.Rounds ∧ ρ.Lands)
/-- **Pieces and nonces,** on all rows, given that the draw does not fail. On a grid this is the end of Lemma 3 (d), for the kept draw and on good matrices,
which is all that the theorems read. Parts (b) and (c), the dropped draws and the chance that a draw fails are not stated. -/
def Drawn : Prop := ∀ ρ ∈ rows, ρ.draws.Near ρ vector ρ.nonceError
/-- A nonce of the samplers lies inside 32 deviations, so it is an input of Lemma 1. -/
def Inside : Prop := ∀ ρ ∈ rows, ∀ A x y, ρ.draws.nonce A x = some y →
  (∀ i, y.1 i ^ 2 ≤ 32 ^ 2 * (32 * ρ.V)) ∧ ∀ i, y.2 i ^ 2 ≤ 32 ^ 2 * ρ.V
/-- Pads and the shift have the laws of the model. -/
def Padded : Prop := ∀ ρ ∈ rows, ρ.Pads ∧ ρ.Shifts
/-- Row 1 of rows.txt, its constants and two values of Total from score.txt, and both tables of kits.txt. -/
def Vectors : Prop := (∀ r ∈ Three.rows.head?, let ρ := r.ρ
    (r.N, ρ.dist, ρ.V, ρ.hid, ρ.L, ρ.g, ρ.bits, ρ.a, ρ.bnd, ρ.level) = (3, .uniform, 129600000, 20000, 0, 3, 6, 2, 781, 1303) ∧
    (ρ.C0, ρ.K1, ρ.M0, ρ.K2) = (23280177836035020691, 1204170030965718138233549, 22766672332800000, 6072129292300766408835) ∧
    ρ.total (-1641103414720) 225208258 (-2571971852676607035) 18446744073709551615 = -6988059221067495144510 ∧
    ρ.total (-1046823015) 56967053 (-2242379796396920938) 12566774096673229136 = 61525709337130756584) ∧
  (Alias.of (lowMasses 3)).thr = [0, 0xdf3c40570fe7e19bd5cf, 0xdd5cb7ac74add56dc0d5, 0xbf7f8c145b44d3fe091a, 0xf061c8a488d2b9a3cc00,
    0xdc6e65823988f7ad6105, 0xca22e6da32cd2884ac8c, 0xb95c1e3ea8bd6e6fbe46] ∧ (Alias.of (lowMasses 3)).alias = [0, 0, 1, 2, 0, 0, 1, 3] ∧
  (Alias.of (lowMasses 4)).thr = [0, 0xe2b78837892f2ab8560f, 0xeff4e4f1caf2fc10d0d5, 0xebb5b383684a6e7517eb, 0xfd599fd520f03094be4a,
    0xd94b891e3dd2ee89d029, 0xc19f48a4ee1e2db54ed3, 0xb5ce7a654ec9a9e2999d, 0xf5968936e7a337c1ff9c, 0xeb2d08122a023b859865, 0xe1348923f604e78f858c,
    0xd7a841e07d0d07cb3c7f, 0xce839bbc54dcc726dac9, 0xc5c231f810bd89e27e4e, 0xbd5fcf83c86b7a46c360, 0xb5586cf9890f6298b92b] ∧
  (Alias.of (lowMasses 4)).alias = [0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 1, 1, 2, 3, 7]

/-! ## Three signers -/
namespace Three
/-- **The rows meet the conditions of Theorem 1.** -/
def RowsFit : Prop := ∀ r ∈ rows ++ wider, Fit r.ρ r.choice
/-- **Bits lost,** by the formula of Table 1 of proofs/ogive-integers.md, lie at most half a hundredth over the figure of the line. -/
def BitsLost : Prop := ∀ r ∈ rows ++ wider,
  204 / r.α + 2 ^ 70 / r.α * logb 2 (1 + 1.21 * (1.01 * r.ρ.omega r.α r.cut)) + 0.033 ≤ (r.lost + 0.5) / 100
/-- The samplers meet the premise on draws. Up to 2^70 attempts they cost under 0.0016, and under 0.002 with the masks, which the Λ_s of Lemma 2 holds at
a lower price. -/
def Sampled : Prop := ∀ r ∈ rows, ∀ Γ : Setting, Γ.At r.ρ → Near Γ r.ρ.errors ∧
  (Γ.Qa ≤ 2 ^ 70 → Λs Γ r.ρ.errors < 0.0016 ∧ Λs Γ r.ρ.errors + maskLoss Γ < 0.002)
/-- The part of the bound of Theorem 1 that the advantages drive: the bound at the level x, without the terms of the front, ε_A, ε₂, ε_cut and ε₃. -/
def driven (Γ : Setting) (κ : Choice) (δ : Errors) (x : ℝ) : ℝ := exp (maskLoss Γ) * (exp (Λs Γ δ) * (((1 + δ.kit) * ec ^ 6) ^ Γ.Qa *
  (1 + 1.21 * (1.01 * Γ.ρ.omega κ.α κ.cut)) ^ (Γ.Qa / κ.α) * (ec ^ (2 * Γ.Qa) * x) ^ (1 - 1 / κ.α)) ^ (1 - 1 / 2 ^ 14 : ℝ)) ^ (1 - 1 / 2 ^ 24 : ℝ)
/-- **The loss at a level.** At a level x of 2^-204 or more this part is at most x times 2 to the bits lost. -/
def AtLevel : Prop := ∀ r ∈ rows, ∀ Γ : Setting, Γ.At r.ρ → Γ.Qa ≤ 2 ^ 70 → ∀ x : ℝ, 1 / 2 ^ 204 ≤ x →
  driven Γ r.choice r.ρ.errors x ≤ 2 ^ (r.lost / 100 : ℝ) * x
/-- On stock pieces the advantage against MLWE is that against the instance of ML-DSA-65. -/
def Stock : Prop := ∀ (Γ : Setting) (B : Core.Caller (model Γ)), Γ.ρ.dist = .uniform → keyTerm B = World.rom.mlwe65 (Core.toKey B)
/-- **Theorem 1 in numbers.** Take one of the rows 1 to 12 with its samplers and at most 2^70 attempts, and let the two advantages sum to at most a level x of
2^-204 or more. Then a win has a chance of at most the terms of the front, plus a floor of Q_a 2^-195 + 2^-218, plus x times 2 to the bits lost. The floor
is about 2^-125 at Q_a = 2^70, and the bits lost show only above it. They count the advantage alone. A reduction may make 2^24 calls of the hash for an
attempt, and the mean of about nine trials is not claimed. On Gaussian pieces MLWE is taken at the law of a piece, which is not the instance of ML-DSA-65. -/
def InNumbers : Prop := ∀ r ∈ rows, ∀ Γ : Setting, Γ.At r.ρ → Γ.Qa ≤ 2 ^ 70 → ∀ (𝒜 : Adversary Γ) q n, Counted 𝒜 q n →
  ∀ x : ℝ, 1 / 2 ^ 204 ≤ x → keyTerm (front 𝒜) + targetTerm (front 𝒜) ≤ x →
    (game Unopened).chance 𝒜 ≤ frontTerm (hashes q n) + (Γ.Qa / 2 ^ 195 + 1 / 2 ^ 218) + 2 ^ (r.lost / 100 : ℝ) * x
end Three

/-! ## Two pairs -/
namespace Pairs
/-- The loss Λ at the order 4,096 on 2^64 K attempts is at most 1,290 on stock pieces and 1,145 on Gaussian ones. The file proofs/ogive.md does not print these
figures. -/
def Losses : Prop := ∀ r ∈ rows, loss r.1 4096 (2 ^ 64 * r.2) ≤ if r.2 = 12 then 1290 else 1145
/-- On stock pieces the advantage against MLWE is that against the instance of ML-DSA-65. -/
def Stock : Prop := ∀ slots (Γ : Setting) (B : Core.Caller (model slots Γ)), Γ.ρ.dist = .uniform → keyTerm B = World.rom.mlwe65 (Core.toKey B)
/-- **Theorem 2 in numbers.** Take one of the rows 13 to 16 with its samplers and at most 2^64 K attempts, and bounds key and target of 0 or more on the two advantages.
Then a win has a chance of at most the terms of the front, plus 2^-218, plus 1.38 (key^0.9996 + target^0.9996). The proof in proofs/ogive.md prints the factor 1.51,
from the loss of two honest signers. The factor counts the advantage alone. A reduction may make 2^16 calls of the hash for an attempt, and no mean number
of trials is claimed. On Gaussian pieces MLWE is taken at the law of a piece, which is not the instance of ML-DSA-65. -/
def InNumbers : Prop := ∀ r ∈ rows, ∀ slots (Γ : Setting), Γ.At r.1 → Γ.Qa ≤ 2 ^ 64 * r.2 → ∀ (𝒜 : Adversary slots Γ) q n, Counted 𝒜 q n →
  ∀ key target : ℝ, 0 ≤ key → 0 ≤ target → keyTerm (front 𝒜) ≤ key → targetTerm (front 𝒜) ≤ target →
    (game Unopened).chance 𝒜 ≤ frontTerm (hashes q n) n + 1 / 2 ^ 218 + 1.38 * (key ^ (0.9996 : ℝ) + target ^ (0.9996 : ℝ))
end Pairs
end Ogive
