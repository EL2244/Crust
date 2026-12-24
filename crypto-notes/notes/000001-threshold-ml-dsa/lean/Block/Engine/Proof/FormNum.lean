import Block.Engine.Proof.FormDef
import Block.Engine.Proof.FormNormBase
import Moulin.Proof.Engine.FormNum
open Common.Gauss
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.Widths.card_const Hiding.Widths.lossH_le Hiding.Widths.rpow_le Hiding.Widths.rpow_neg_nat
  Hiding.Widths.width_b Hiding.Widths.width_c Hiding.Widths.width_n Hiding.cost)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {ι : Type}

namespace Widths
open MoulinBlock.Engine.Hiding.Lengths

end Widths
open MoulinBlock.Engine.Hiding.Widths

theorem cost_three : cost (fun _ : Fin 656 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004] 11927832 *
    cost (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035] 98560 *
    cost (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035] 45312 ≤ grow (-83) := by
  rw [cost, cost, cost, card_const, card_const, card_const, width_n, width_b, width_c]
  have hn := lossH_le (656 * (16384 / 1)) 11927832 (v := (16476570255361 ^ 2 / (174.24 * 91446778649650969693940600) + 0.0363)⁻¹) (k := (128 : ℕ))
    (by norm_num) (by norm_num) (by norm_num) (rpow_neg_nat 128).le (by norm_num)
  have hb := lossH_le (4 * (16384 / 1)) 98560 (v := (1 / 17.64 + 0.0073)⁻¹) (k := 99.5) (by norm_num) (by norm_num)
    (by norm_num) (rpow_le (x := 1.415) (a := 5) (b := 100) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hc := lossH_le (44 * (16384 / 16)) 45312 (v := (1 / 17.64 + 0.0039)⁻¹) (k := (109 : ℕ))
    (by norm_num) (by norm_num) (by norm_num) (rpow_neg_nat 109).le (by norm_num)
  refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hn) (ENNReal.ofReal_le_ofReal hb))
    (ENNReal.ofReal_le_ofReal hc)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [show (-83 : ℝ) = -((83 : ℕ) : ℝ) by norm_num, rpow_neg_nat]; norm_num
end MoulinBlock.Engine.Hiding
