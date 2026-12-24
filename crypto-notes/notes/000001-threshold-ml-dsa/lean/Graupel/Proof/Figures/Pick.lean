import Shared.Gauss.Lemmas.WhiteoutGESib
set_option maxRecDepth 8000
namespace Graupel.Proof.Figures
open Classical Finset
open Shared.Mldsa.Sib3 (ball mem_ball card_ball)
open scoped ENNReal
theorem card_pos : (0 : ℝ) < (Nat.choose 256 49 : ℝ) * 2 ^ 49 := by
  have : (0 : ℝ) < Nat.choose 256 49 := by exact_mod_cast Nat.choose_pos (by norm_num)
  positivity
theorem card_cast : ((#(ball 49) : ℕ) : ℝ) = (Nat.choose 256 49 : ℝ) * 2 ^ 49 := by
  rw [card_ball, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
end Graupel.Proof.Figures
