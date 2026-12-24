import Graupel.Proof.TwoRoundTable
open Graupel.Proof
noncomputable section
namespace Graupel.Lem
open Classical Finset Graupel.Proof.Games Common Real
open Common.Hop (val)
open scoped ENNReal

theorem flood_factor {T : ℕ} (h : T ≤ 128) : exp (Two.Flood.lnR T 0) ≤ 1.048 := by
  have p : lockPlaces T ≤ 16384 := by unfold lockPlaces; split_ifs <;> omega
  have p' : (lockPlaces T : ℝ) ≤ 16384 := by exact_mod_cast p
  have n : (T : ℝ) ≤ 128 := by exact_mod_cast h
  have m : (T : ℝ) * (4097 + lockPlaces T) ≤ 128 * (4097 + 16384) := by gcongr
  have l : Two.Flood.lnR T 0 ≤ 0.04671 := (Two.Flood.lnR_le 0 rfl).trans (by push_cast; linarith)
  refine (exp_le_exp.2 l).trans ((exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num)).trans ?_)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem smudging : Smudging := fun T N _ Q σ α R g p fin s a hT hN hfin ha ha' =>
  ((Two.Round.hopText.1 T 0 hT) N Q σ α R g p fin s a hN hfin ha ha').trans
    (ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.ofReal_le_ofReal (flood_factor hT)) le_rfl) (by
      have : 1 / a ≤ 1 := (div_le_one (by linarith)).2 ha.le
      linarith))
end Graupel.Lem
