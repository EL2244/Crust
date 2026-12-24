import LowerBounds.Joint.Statement.Nonce

/-!
# Just past the wrap, only values at the two ends are hidden

Statements only; `LowerBounds.Joint.Main` proves each claim.

`ClaimProtocol` needs `2^D W < q`, which the standard's nonce misses at `D = 3` by a tenth of a percent. There an alternating sum
can reach `q`, but only if all of its `2^(D+1)` values lie near the ends of the interval, as a scaled parity does. A nonce that
seldom lies there gains little.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- The chance that `v` parties, each given one of `D + 1` colours at random, show every colour. -/
def allColours (D v : ℕ) : ℝ := ∑ j ∈ range (D + 2), (-1) ^ j * ((D + 1).choose j : ℝ) * (1 - j / (D + 1)) ^ v

/-- How far `y` lies inside the strips of width `a` at the two ends of `[lo, lo + W]`. -/
def nearEnds (lo W a y : ℝ) : ℝ := max 0 (a - min (y - lo) (lo + W - y))

/-- **Near the wrap.** In a protocol of messages alone among `T` parties, let `Y` stay in `[lo, lo + W]` and have degree `D`
modulo `q`, with `2^D W < 2 q`. Let `a` exceed the overshoot, `2^D W - q < 2^(D+1) a`, and let `C` have `v - D ≤ C · allColours D v`
for all `v ≤ T`. Then the hidden variances sum to at most `D Var(Y) + C q² E[nearEnds] / (2^(D+1) a - (2^D W - q))`. For the
standard's uniform nonce at `D = 3` and `a = 1023` the factor of `C` is 0.094 of the variance, and `C` is a little over
`T - 3` from `T = 14` on. From `T = 4` on, `C ≥ 32/3`, which leaves the bound for one party just under 100% at `T = 4`. As `T` grows the bound for one party tends to
9.4%, a fixed fraction, so degree 3 may hide that much. -/
def ClaimNearWrap : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    (π : Protocol ι X K M A B) (q lo W a C : ℝ) (D : ℕ) (Y : (K × ∀ i, X i) → ℝ),
    π.Plain → (∀ z, lo ≤ Y z ∧ Y z ≤ lo + W) → CongDeg π.see q D Y → 2 ^ D * W < 2 * q → 2 ^ D * W - q < 2 ^ (D + 1) * a →
    0 ≤ C → (∀ v ≤ Fintype.card ι, (v : ℝ) - D ≤ C * allColours D v) →
    ∑ h, π.hiddenVar Y h ≤
      D * π.var Y + C * (q ^ 2 * π.mean (fun z => nearEnds lo W a (Y z)) / (2 ^ (D + 1) * a - (2 ^ D * W - q)))

/-- **The standard's range at degree 3.** Among at most 18 parties, such as 17 signers and a coordinator, let `Y` lie in the
standard's range, have degree 3 modulo `q`, and visit the strips of width 1,023 at the ends no more than a uniform value does
(mean at most 1). Then the hidden variances sum to at most `3 Var(Y)` plus 1.46 times the variance of a uniform draw, so for
such a draw one of 17 signers hides at most 27%. -/
def ClaimStockDegreeThree : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}
    (π : Protocol ι X K M A B) (lo : ℝ) (Y : (K × ∀ i, X i) → ℝ), Fintype.card ι ≤ 18 → π.Plain →
    (∀ z, lo ≤ Y z ∧ Y z ≤ lo + (2 ^ 20 - 1)) → CongDeg π.see 8380417 3 Y →
    π.mean (fun z => nearEnds lo (2 ^ 20 - 1) 1023 (Y z)) ≤ 1 →
    ∑ h, π.hiddenVar Y h ≤ 3 * π.var Y + 1.46 * ((2 ^ 40 - 1) / 12)

end LowerBounds.Joint
