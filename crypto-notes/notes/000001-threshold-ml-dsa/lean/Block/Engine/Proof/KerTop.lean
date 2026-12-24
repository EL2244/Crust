import Block.Engine.Proof.BaseEach
import Moulin.Proof.Engine.KerTop
open _root_.Common Moulin.Base MoulinBlock.Engine Moulin.Engine.Ker
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Ker.BindsA Ker.BindsC Ker.bindsA_le Ker.bindsC_le lawH_eq lawOf_pure)
end MoulinBlock.Engine
namespace Shared.Circuit
namespace Stock
namespace Moulin
namespace Four
namespace Ker
open Classical Finset Module
open scoped ENNReal
variable {G : Setup}

theorem _root_.MoulinBlock.Engine.Ker.mean_string_Ae (H : Bytes → Out) (g : (Fin 6 → Fin 6 → O) → ℝ≥0∞) : mean (lawH H (crs (G := G))) (fun s => g s.Ae) =
    mean (lawH H (family fun _ : Fin 6 => family fun _ : Fin 6 => elt 16 (below Q0))) g := by
  simp only [lawH_eq, crs, lawOf_bind, lawOf_pure, mean_bind, mean_pure, mean_const]
theorem _root_.MoulinBlock.Engine.Ker.mean_string_ca (H : Bytes → Out) (g : O → ℝ≥0∞) : mean (lawH H (crs (G := G))) (fun s => g s.ca) =
    mean (lawH H (elt 1 (below Q0))) g := by
  simp only [lawH_eq, crs, lawOf_bind, lawOf_pure, mean_bind, mean_pure, mean_const]
end Ker
open Classical
open scoped ENNReal

theorem _root_.MoulinBlock.Engine.kernels : Kernels := by
  intro G
  have split (s : Crs G) : ((if s.Binding then 0 else 1) : ℝ≥0∞) ≤
      (if Ker.BindsA s.Ae then 0 else 1) + (if Ker.BindsC s.ca then 0 else 1) := by
    by_cases hA : Ker.BindsA s.Ae
    · by_cases hC : Ker.BindsC s.ca
      · rw [if_pos (show s.Binding from ⟨hA, hC⟩)]; exact bot_le
      · rw [if_neg hC]; split_ifs <;> simp
    · rw [if_neg hA]; split_ifs <;> simp
  refine (mean_mono _ fun s _ => split s).trans ?_
  rw [mean_add, Ker.mean_string_Ae 0 fun A => if Ker.BindsA A then 0 else 1,
    Ker.mean_string_ca 0 fun c => if Ker.BindsC c then 0 else 1]
  refine (add_le_add (Ker.bindsA_le 0) (Ker.bindsC_le 0)).trans ?_
  have h2 : (1 : ℝ≥0∞) / 2 ^ 98304 ≤ 1 / 2 ^ 93000 / 2 := by
    rw [div_eq_mul_inv (1 / 2 ^ 93000), one_div, one_div, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_succ]
    exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (by norm_num)
  calc (1 : ℝ≥0∞) / 2 ^ 98304 + 1 / 2 ^ 98304 ≤ 1 / 2 ^ 93000 / 2 + 1 / 2 ^ 93000 / 2 := add_le_add h2 h2
    _ = 1 / 2 ^ 93000 := ENNReal.add_halves _
end Four
end Moulin
end Stock
end Shared.Circuit
