import Pingo.Relation.Witness.Honest
import Pingo.Relation.Joins.Main

/-! # What a prover stays free to choose -/
noncomputable section
namespace Pingo.Relation.Witness
open Finset Coin Scores

/-- For the early values of the scene, the least and the largest allowed score are -2 and 14, by the closed form. -/
theorem ends_met : least row c matrix 3100000000 (some (early 1)) = (-2 : ℤ) ∧
    largest row c matrix 3100000000 (some (early 1)) = (14 : ℤ) := by
  have h : 13 ∈ scores row 1 := scores_met.1
  have F := formula row c matrix 3100000000 (early 1) row_tuned
  have pad : padOf row c kappa = 173428 := by rw [padOf, kc_sq]; decide +kernel
  have ψ : (early 1).product row c matrix = -1932934736753000 :=
    (turned 1 (padOf row c kappa)).trans (by rw [pad]; norm_num)
  obtain ⟨lo, hi⟩ := F.2.1 ((F.1 13).1 h).1
  rw [lo, hi, ψ]
  exact ⟨congrArg _ (by decide +kernel), congrArg _ (by decide +kernel)⟩

/-- The radius 0, far below the start of the named shell 2, meets all equations with the score 0. -/
theorem radius_free : let k : Pick :=
      { radius := 0, gap := 7374370726287385786, root4 := ![1, 0, 0], y1 := 12278860843218870283, y2 := 3609950710,
        z := 6429309379 }
    Holds row (pub 2211) k.shared ∧ Names k.shared 2 ∧ k.shared.score (pub 2211) = 0 := by
  intro k
  rw [Holds, left_eq, right_eq, Names]
  decide +kernel

/-- The direction zero meets all equations, with the score -1. -/
theorem direction_free : let k : Pick :=
      { g := 0, product := 0, gap := -1849001310567390022, root1 := ![16400, 0, 1], y1 := 14203272910473066242,
        y2 := 4513790884, z := 4967486860 }
    Holds row (pub 2210) k.shared ∧ (∀ t, k.shared.a t = 0) ∧ k.shared.score (pub 2210) = -1 := by
  intro k
  rw [Holds, left_eq, right_eq]
  decide +kernel

end Pingo.Relation.Witness
