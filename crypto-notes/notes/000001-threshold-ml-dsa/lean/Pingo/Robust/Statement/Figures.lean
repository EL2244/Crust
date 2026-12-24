import Pingo.Robust.Statement.Responses
import Pingo.Bound.Statement

/-! # Robust Pingo: the figures of Theorem 1, and strikes

The bound of Theorem 1 is that of proofs/pingo.md (`Bound/Statement/Terms`) with the changes that the theorem lists. `Loss` and `Free` are the two figures that
proofs/pingo-robust.md prints for it, `Whole` joins them, `Blocks` ties `s_block` and the count of
kept pieces to the entries of R1, and `Added` checks two of the added terms. All five are arithmetic and bound no forger. `Strikes` is the chance that an audit makes an honest party late, given
the chances of a failed nonce test at the levels 12 and 40, whose thresholds are left out. -/
noncomputable section
namespace Pingo.Robust
open Real Finset Common
open Pingo.Bound (Printed Keys proofSum halvedSum proofEntry)
open Glaze.Terms (es)
open Coin (Row eps)

/-- `2^(-x)`. -/
abbrev bits (x : ℝ) : ℝ := Glaze.Terms.bits x

/-- The terms of proofs/pingo.md, with the number of parties, the count `Q_t` of tests and the advantage against the keys for claims. -/
structure Terms extends Bound.Terms where (N Qt : ℕ) (euf : ℝ)
namespace Terms
variable (t : Terms)
def once : ℝ := t.toTerms.once + (t.Qh : ℝ) ^ 2 * bits 511
def run : ℝ := t.toTerms.run + t.N * t.euf + t.Qh * bits 254 + t.N * bits 130
def chk : ℝ := t.toTerms.chk + t.Qt * bits 181 + t.Qh * bits 253 + t.Qa * t.T * bits 166.5
def factor : ℝ := t.Z ^ t.Qa * cutFactor ^ (t.active * t.Qa) * es ^ ((2 * t.active + 2) * t.Qa) * exp (0.51 * t.Qs * t.α' * eps ^ 2)
def core : ℝ := t.mid + t.factor * (t.post + t.ηK * (t.advK + t.advST)) ^ (1 - 1 / t.α')
def outer (x : ℝ) : ℝ := exp (t.α₁ * t.c₀ + bits 5.9) * (exp t.Λs * x ^ (1 - bits 14)) ^ (1 - 1 / t.α₁)
/-- The bound of Theorem 1. -/
def bound : ℝ := t.once + t.R * (t.run + t.coin + t.chk + t.outer t.core)
end Terms
/-- `s_block` with the entries of R1: `f + 1` honest signers on one kept piece, or `T` on two. -/
def sBlock (ρ : Row) (L : Limits) : ℝ := max ((ρ.T - ρ.f : ℕ) * (proofSum + L.sum)) (ρ.T * (halvedSum + L.sum / 2)) / 4 ^ 43
/-- The rows with their bounds, the figures of lean/Pingo/Bound/Statement/Terms.lean and an order `α₁` near the best one. -/
def lines : List ((Row × Limits) × Printed × ℕ) := limits.zip [((Bound.lines[5]).2, 2310), ((Bound.lines[8]).2, 1690), ((Bound.lines[9]).2, 1530)]
/-- The terms lie on a row and under the caps, as in `Bound.Terms.OnLine`. -/
structure Terms.OnLine (t : Terms) (x : (Row × Limits) × Printed × ℕ) : Prop where
  base : { t.toTerms with sBlock := 0, α₁ := x.2.1.order }.OnLine (x.1.1, x.2.1)
  sBlock : 0 ≤ t.sBlock ∧ t.sBlock ≤ sBlock x.1.1 x.1.2
  order : t.α₁ = x.2.2

/-- **The loss.** At advantages that sum to `2⁻¹⁹²` or more, the last term loses at most 0.06 bit more than the 0.41, 0.53 and 0.56 bit that
code/calc/variants/pingo_terms.out prints for Pingo. The limits of `Bound.Loss` hold here. -/
def Loss : Prop := lines.map (·.2.1.lost2) = [41, 53, 56] ∧ (∀ x ∈ lines, (x.1.1, x.2.1) ∈ Bound.lines) ∧ ∀ x ∈ lines, ∀ t : Terms, t.OnLine x →
  bits 192 ≤ t.advK + t.advST → t.outer t.core ≤ (2 : ℝ) ^ ((x.2.1.lost2 + 6 : ℝ) / 100) * (t.advK + t.advST)

/-- **The terms that read no call** sum to at most `2^(-89.6)` for each key, at `Q_t ≤ 2⁷⁶` and `N ≤ 25`, before the factors and powers. -/
def Free : Prop := ∀ (t : Terms) (k : Keys), t.Caps → t.Qt ≤ 2 ^ 76 → t.N ≤ 25 → k.N = t.N → t.runK = k.run t.Qh →
  t.run + t.coin + t.chk + t.mid + t.post ≤ bits 89.6 + t.N * t.euf + t.Qh * bits 250.3 + (t.Qh : ℝ) ^ 2 * bits 512

/-- **The whole bound on a row**, for each `y ≥ 2⁻¹⁹²` that bounds the sum of the two advantages. Its term that reads no call is `R 2^(-89.6)`. At `Q_h = 2¹⁸⁰` the term
`Q_h 2^(-250.3)` leads the terms that read no advantage, at `R 2^(-70.3)`. `R` counts key generations, not deals as in `InNumbers`, and `R = 2³²`
(proofs/pingo.md sets no cap on it) gives `2^(-57.6)` and `2^(-38.3)`. -/
def Whole : Prop := ∀ x ∈ lines, ∀ (t : Terms) (k : Keys) (y : ℝ), t.OnLine x → t.Qt ≤ 2 ^ 76 → t.N ≤ 25 → k.N = t.N → t.runK = k.run t.Qh →
  0 ≤ t.advK + t.advST → t.advK + t.advST ≤ y → bits 192 ≤ y →
  t.bound ≤ t.once + t.R * (bits 89.6 + t.N * t.euf + t.Qh * bits 250.3 + (t.Qh : ℝ) ^ 2 * bits 512 + (2 : ℝ) ^ (0.62 : ℝ) * y)

/-- **Blocks.** The proofs and the entries of R1 of `n` honest signers have squares that sum to at most `s_block`. Under the caps at most `2⁸¹` pieces are kept. -/
def Blocks : Prop := ∀ x ∈ limits, (∀ (n : ℕ) (two : Bool) (known : Fin n → Fin 13 → ℤ) (s : Fin n → Relation.Shared ℤ) (y : Fin n → Vec 5 ℤ) (e : Fin n → Vec 6 ℤ),
    (∀ i, Squares.Table (known i) (s i)) → (∀ i h, squares (y i) (e i) h ≤ (x.2.at h : ℤ) ^ 2) → n ≤ (if two then x.1.T else x.1.T - x.1.f) →
    ∑ i, (∑ u, (proofEntry (known i) (s i) two u).square + ∑ u, (x.2.entry (y i) (e i) two u).square) ≤ sBlock x.1 x.2) ∧
  Bound.pieces x.1 (2 ^ 64) (2 ^ 62) + 2 * (2 ^ 64 * x.1.T * 2860) ≤ 2 ^ 81

/-- **Two of the added terms**, for a test in either field and for the bounds of R1 in one attempt. The third figure is the price of a call in Lemma R (d): two showings, a
folding, a seal and the weights. -/
def Added : Prop := 4 / (q : ℝ) ^ 8 + 4 / prime ≤ bits 181 ∧ 11 * bits 170 ≤ bits 166.5 ∧
  2 / prime + 2 / (q : ℝ) ^ 8 + (bits 253 + bits 384) + 2 / (q : ℝ) ^ 8 ≤ bits 181

/-- **Strikes.** Let audits be independent, each a strike with chance at most `1.01 · 2⁻¹²` and a failure at level 40 with chance at most `1.01 · 2⁻⁴⁰`. Nine strikes among the last 1,024 audits, or one such failure, come
within `n` audits with chance at most `n 2^(-39.8)`. -/
def Strikes : Prop := ∀ (n : ℕ) (ν : Fin n → PMF (Bool × Bool)), (∀ t, ((ν t).toOuterMeasure {x | x.1}).toReal ≤ 1.01 * bits 12) →
  (∀ t, ((ν t).toOuterMeasure {x | x.2}).toReal ≤ 1.01 * bits 40) →
  ((indep ν).toOuterMeasure {x | ∃ t, (x t).2 ∨ 9 ≤ #{s | s ≤ t ∧ t.val < s.val + 1024 ∧ (x s).1}}).toReal ≤ n * bits 39.8

end Pingo.Robust
