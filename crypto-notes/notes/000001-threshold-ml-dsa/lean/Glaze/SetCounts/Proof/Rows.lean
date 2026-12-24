import Glaze.SetCounts.Statement.Rows
import Glaze.Counted.Proof.Rows
/-! # The rows: arithmetic on the tables -/
namespace SetCounts
open Finset
open Glaze.Game.Joined

theorem budgets : Budgets := by unfold Budgets; decide +kernel
theorem ranges : Ranges := by unfold Ranges; decide +kernel
/-- The weights for one signer, times `2²⁴ D κ̄`. -/
def singles : List (ℕ × List ℤ) := [(1, [3203406848, 2535586944, 83886080]), (2, [2131735680, 888807504, 236751808]), (3, [6693800960, 1344312960, 301989888]), (4, [2783005760, 541463288, 382238976]), (5, [5181194240, 1873127424, 201326592]), (6, [2510631552, 676665704, 326973168]), (7, [7242274560, 1162507552, 335544320]), (8, [2862236768, 500689056, 400046872]), (9, [720005328, 223932040]), (10, [374604984, 356996236]), (11, [2778993920, 542476328, 382092816]), (12, [2860916288, 501021696, 399998992])]
theorem weights : Weights := by
  have : ∀ x ∈ table, (let κ := x.key; let γ (z : ℕ) : ℚ := (((singles.lookup x.number).getD []).getD (z - 1) 0 : ℤ) / κ.whole
      κ.Balanced γ ∧ round (1000 * κ.variance γ κ.α) = x.rest ∧ κ.largest γ κ.α x.width.1 < 2 ^ 52 ∧ κ.largest γ κ.α x.width.2 < 2 ^ 52) ∧
      (x.key.top ≤ x.key.m ∧ ∀ z ∈ Icc 1 x.key.top, x.key.fold z ≠ 0) ∧ x.key.D ∈ [2520, 420] ∧ 1 ≤ x.width.1 ∧ x.inner ∈ [28, 129, 297] ∧
      ∀ z ∈ Icc 1 x.key.top, 4 < Counted.Class.steps x.key.α x.width.1 z ∧ 4 < Counted.Class.steps x.key.α x.width.2 z := by
    unfold Counted.Class.Balanced; decide +kernel
  exact fun x hx => have ⟨a, b, c⟩ := this x hx; ⟨⟨_, a⟩, fun _ _ => Counted.unique b.1 b.2, c⟩
theorem figures : Figures := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (show _ ≤ (0.56 * 2.7182818286 / 40 : ℝ) by gcongr; exact Real.exp_one_lt_d9.le) _) (by norm_num)
end SetCounts
