import Rime.Proof.Figures.Defs
import Rime.Proof.Figures.StockGiven
import Rime.Proof.Figures.StockVoid
open Common
noncomputable section
namespace Rime.Constants
open Classical Finset Shared.Games
open scoped ENNReal
theorem stock_given : PieceDist.uniform.given = PieceDist.uniform.exact := Stock.given_eq
theorem stock_void : ((unif Strings).map stockPiece) none ≤ .ofReal (2 ^ (-340 : ℤ)) := stock_void'
theorem moment_self {α : Type} (a : ℝ) (p : PMF α) : moment a p p ≤ 1 := by
  refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun x => ?_) p.tsum_coe
  by_cases h : p x = 0
  · by_cases a0 : 0 < a
    · simp [h, ENNReal.zero_rpow_of_pos a0]
    · have : 0 < 1 - a := by linarith [not_lt.1 a0]
      simp [h, ENNReal.zero_rpow_of_pos this]
  · rw [← ENNReal.rpow_add _ _ h (p.apply_ne_top x), add_sub_cancel, ENNReal.rpow_one]
theorem stock_moment : moment 16384 PieceDist.uniform.given PieceDist.uniform.exact ≤ 1 := stock_given ▸ moment_self _ _
end Rime.Constants
