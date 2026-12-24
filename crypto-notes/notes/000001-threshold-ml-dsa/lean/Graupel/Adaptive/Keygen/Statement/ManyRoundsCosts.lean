import Graupel.Adaptive.Keygen.Statement.ManyRounds
/-! # Many key generations on real messages: how the size reads the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules draw)
open Net (Seat rivals)
open Rounds (tosses)

/-- The sum in Holds Net.plain is the size if, for each guess, the terms of the engine are their constants, no collision is found
and the other advantages are 0. -/
def Reads : Prop := ∀ T N (J : Rounds.Joint N) loads (E : Evaluator) (F : Primitives E) c n Q (A : Adversary T J F) (qH q M m : ℕ) ε, T ≤ N →
  let ρ (h : Seat N) := rules N N (rivals N h) 0 n; let P (h : Seat N) := (draw (after T J loads F c Q h) N N (rivals N h) 0).after layout
  let B (h : Seat N) := cell T J loads F c n Q h A; let X (h : Seat N) (g : ℕ) := forger T J loads F c n Q h g A
  (∀ h, (P h).trapdoorTerms (ρ h) (B h) = N / 2 ^ 294 ∧ (P h).hidingTerms (ρ h) (B h) = n * 2 ^ (-135 : ℝ) ∧ ∀ g,
    let S := After.central F T N (X h g)
    After.advCollision F T N (X h g) = 0 ∧ After.Ideal.table c.late S = 0 ∧ After.advGenerator c.late After.drawn S = 0 ∧
      After.advLock c.late After.drawn S = 0 ∧ After.advForgery c.late After.drawn S = 0) →
  ∑ h : Seat N with h.val < T, (tosses q m + (P h).trapdoorTerms (ρ h) (B h) + soundnessError n + Moulin.Engine.factor n *
    ((P h).hidingTerms (ρ h) (B h) + ∑ g ∈ range Q, (Keygen.Links.guesses (q + 128 * M) M + checks (qH + 16390 * M) +
      price (Net.plain T N F c ε (X h g) (qH + 16390 * M) (M + 1))))) = size T N n Q qH q M m ε
end Graupel.Adaptive.Keygen.ManyRounds
