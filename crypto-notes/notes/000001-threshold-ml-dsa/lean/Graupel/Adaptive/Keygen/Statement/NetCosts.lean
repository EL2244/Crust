import Graupel.Adaptive.Keygen.Statement.Cell
/-! # Graupel with no dealer under adaptive corruption, on the lattice engine: the size of the bound

The figures hold the terms of the engine that are no advantages, for n starts of each party. They leave out the terms of real
messages. At T = 2, 17 and 67 part (a) of Theorem B in proofs/adaptive-graupel.md gives, by code/calc/security/adaptive-graupel-keys.py, 2 ^ (-127.8), 2 ^
(-124.7) and 2 ^ (-122.8) for one run and few calls,
and 2 ^ (-124.6), 2 ^ (-122.1) and 2 ^ (-120.2) at 2 ^ 128 calls. The number n counts starts in rounds 0 to 22 alone, and one
session goes on, so the figures for 2 ^ 20 starts do not compare with those of Theorem B for 2 ^ 20 key generations (about
2 ^ (-107.8) at T = 2). The bound has T (32 N + 8 n) terms of LWE, 525,312 at T = N = 128 and n = 1, where Theorem B has 8,704. The limits on the solvers' work in Costs and in
Keygen.Program.Statement.Joined hold here too. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules draw)

/-- The bound of OnNetwork plain if all advantages are 0. -/
def size (T N n qH M : ℕ) (ε : ℝ) : ℝ := let m := calls (qH + 6 * M) (M + 1)
  T * (N / 2 ^ 294 + soundnessError n + Moulin.Engine.factor n * (n * 2 ^ (-135 : ℝ) + checks (qH + 6 * M) +
    price (bound m ε (m / 2 ^ 256) 0 0)))
/-- The sum in OnNetwork plain is this size if, for each guess, the terms of the engine are their constants, no collision is
found and the other advantages are 0. -/
def Reads : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) (qH M : ℕ) ε, T ≤ N →
  let ρ (h : Seat N) := rules N N (rivals N h) 0 n; let P (h : Seat N) := (draw (alone T N F c h) N N (rivals N h) 0).after layout
  let B (h : Seat N) := cell T N loads D F c n h A
  let X (h : Seat N) := Solo.forger T N F c h.party (soloist T N loads D F c n h A)
  (∀ h, let S := After.central F T N (X h)
    (P h).trapdoorTerms (ρ h) (B h) = N / 2 ^ 294 ∧ (P h).hidingTerms (ρ h) (B h) = n * 2 ^ (-135 : ℝ) ∧
    After.advCollision F T N (X h) = 0 ∧ After.Ideal.table c.late S = 0 ∧ After.advGenerator c.late After.drawn S = 0 ∧
      After.advLock c.late After.drawn S = 0 ∧ After.advForgery c.late After.drawn S = 0) →
  ∑ h : Seat N with h.val < T, ((P h).trapdoorTerms (ρ h) (B h) + soundnessError n + Moulin.Engine.factor n *
    ((P h).hidingTerms (ρ h) (B h) + checks (qH + 6 * M) + price (plain T N F c ε (X h) (qH + 6 * M) (M + 1)))) = size T N n qH M ε
/-- The size at T = N and 2 ^ 64 other moves: for one start of each party at 2 ^ 84 and at 2 ^ 128 calls, and for 2 ^ 20 starts
at both counts. -/
def Small : Prop := ∀ x ∈ [(2, -127.8, -123.7, -109.6), (17, -124.7, -120.6, -106.5), (67, -122.7, -118.6, -104.5),
    ((128 : ℕ), (-121.8 : ℝ), (-117.7 : ℝ), (-103.6 : ℝ))], let s (n qH : ℕ) := size x.1 x.1 n qH (2 ^ 64) (2 ^ (-130.91 : ℝ))
  s 1 (2 ^ 84) ≤ 2 ^ x.2.1 ∧ s 1 (2 ^ 128) ≤ 2 ^ x.2.2.1 ∧ s (2 ^ 20) (2 ^ 84) ≤ 2 ^ x.2.2.2 ∧ s (2 ^ 20) (2 ^ 128) ≤ 2 ^ x.2.2.2
def Figures : Prop := Reads ∧ Small
end Graupel.Adaptive.Keygen.Net
