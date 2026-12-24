import Graupel.Adaptive.Keygen.Statement.Rounds
/-! # Graupel with no dealer under adaptive corruption, in all rounds on real messages: the size of the bound

The figures hold all terms that are no advantages, for n starts of each party, 2 ^ 64 messages in the later rounds, 2 ^ 64 orders
in the engine's rounds and 2 ^ 180 calls of G. The guesses of tags, openings and pieces add under 2 ^ (-148) to each of the T terms.
The secret streams are a random function that a fall opens, so no term for the keys or the PRF of key generation or for a collision of digests is here.
At T = 2 and 2 ^ 128 calls, the term of Theorem B in proofs/adaptive-graupel.md for a search for keys would move the size from 2 ^ (-123.8), which Small bounds by 2 ^ (-123.7), to 2 ^ (-123.5). The guesses add
2 ^ (-147.8) to 2 ^ (-141.8) in all, where that theorem has 2 ^ (-146) once, and they void the bound from 2 ^ 253.9 calls of G at T = 2 and
from 2 ^ 250.9 at T = 128. The missing factor for many sessions is 20 bits on the terms of ML-DSA at n = 2 ^ 20 (all computed). The
remarks of NetCosts on n and on the number of terms of LWE, and those of Rounds on work, hold here too. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Links (guesses)
open Graupel.Keygen.Program (layout rules draw)
open Net (Seat rivals)

/-- The bound of Holds Net.plain if all advantages are 0. -/
def size (T N n qH q M m : ℕ) (ε : ℝ) : ℝ := let k := calls (qH + 6 * M) (M + 1)
  T * (tosses q m + N / 2 ^ 294 + soundnessError n + Moulin.Engine.factor n * (n * 2 ^ (-135 : ℝ) + guesses q M + checks (qH + 6 * M) +
    price (bound k ε (k / 2 ^ 256) 0 0)))
/-- The sum in Holds Net.plain is this size if, for each guess, the terms of the engine are their constants, no collision is found
and the other advantages are 0. -/
def Reads : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c n (A : Adversary T J F) (qH q M m : ℕ) ε, T ≤ N →
  let ρ (h : Seat N) := rules N N (rivals N h) 0 n; let P (h : Seat N) := (draw (after T J loads F c h) N N (rivals N h) 0).after layout
  let B (h : Seat N) := cell T J loads F c n h A; let X (h : Seat N) := forger T J loads F c n h A
  (∀ h, let S := After.central F T N (X h)
    (P h).trapdoorTerms (ρ h) (B h) = N / 2 ^ 294 ∧ (P h).hidingTerms (ρ h) (B h) = n * 2 ^ (-135 : ℝ) ∧
    After.advCollision F T N (X h) = 0 ∧ After.Ideal.table c.late S = 0 ∧ After.advGenerator c.late After.drawn S = 0 ∧
      After.advLock c.late After.drawn S = 0 ∧ After.advForgery c.late After.drawn S = 0) →
  ∑ h : Seat N with h.val < T, (tosses q m + (P h).trapdoorTerms (ρ h) (B h) + soundnessError n + Moulin.Engine.factor n *
    ((P h).hidingTerms (ρ h) (B h) + guesses q M + checks (qH + 6 * M) + price (Net.plain T N F c ε (X h) (qH + 6 * M) (M + 1)))) =
    size T N n qH q M m ε
/-- The size at T = N: for one start of each party at 2 ^ 84 and at 2 ^ 128 calls, and for 2 ^ 20 starts at both counts. -/
def Small : Prop := ∀ x ∈ [(2, -127.8, -123.7, -109.6), (17, -124.7, -120.6, -106.5), (67, -122.7, -118.6, -104.5),
    ((128 : ℕ), (-121.8 : ℝ), (-117.7 : ℝ), (-103.6 : ℝ))], ∀ q ≤ 2 ^ 180,
  let s (n qH : ℕ) := size x.1 x.1 n qH q (2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ))
  s 1 (2 ^ 84) ≤ 2 ^ x.2.1 ∧ s 1 (2 ^ 128) ≤ 2 ^ x.2.2.1 ∧ s (2 ^ 20) (2 ^ 84) ≤ 2 ^ x.2.2.2 ∧ s (2 ^ 20) (2 ^ 128) ≤ 2 ^ x.2.2.2
/-- The size is the sum of the bound, and it is small. -/
def Figures : Prop := Reads ∧ Small
end Graupel.Adaptive.Keygen.Rounds
