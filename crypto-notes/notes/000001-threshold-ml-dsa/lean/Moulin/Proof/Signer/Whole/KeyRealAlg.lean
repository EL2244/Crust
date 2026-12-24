import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Signer.Whole.Base
import Moulin.Proof.Signer.Whole.Lines
noncomputable section
namespace Moulin.Proof.Up.KeyReal
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {F ι : Type}

theorem weighed_int [CommRing F] (g : Weights) (s : Vec 5 ℤ) (l : Fin 21) :
    weighed g (fun i => (s i : F)) l = (weigh g s l : F) := by
  simp only [weighed, weigh, Int.cast_sum, Int.cast_mul]
theorem row_small {n : ℕ} (g : Fin n → Fin 256) {s : Fin n → ℤ} (h : size s ≤ 15) :
    |∑ i, ((g i).val - 128 : ℤ) * s i| ≤ n * 1920 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1920 fun i _ => ?_).trans (by simp))
  have a : (s i).natAbs ≤ 15 := (le_sup (f := fun i => (s i).natAbs) (mem_univ i)).trans h
  have b := (g i).2
  rw [abs_mul]
  have x : |((g i).val - 128 : ℤ)| ≤ 128 := abs_le.2 ⟨by omega, by omega⟩
  have y : |s i| ≤ 15 := by rw [← Int.natCast_natAbs]; omega
  exact (mul_le_mul x y (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem wraps {w : ℤ} (hw : |w| ≤ 1280 * 1920) (c : Fp) : w - ((w : Fp) + c).valMinAbs = -c.valMinAbs ∨
    w - ((w : Fp) + c).valMinAbs = -c.valMinAbs + if 0 ≤ c.valMinAbs then 16476570255361 else -16476570255361 := by
  have d : ((P : ℕ) : ℤ) ∣ ((w : Fp) + c).valMinAbs - w - c.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, ZMod.coe_valMinAbs]
    ring
  have y := ZMod.valMinAbs_mem_Ioc ((w : Fp) + c)
  have b := ZMod.valMinAbs_mem_Ioc c
  have p : ((P : ℕ) : ℤ) = 16476570255361 := rfl
  rw [p] at d y b
  generalize ((w : Fp) + c).valMinAbs = Y at d y ⊢
  generalize c.valMinAbs = B at d b ⊢
  rw [Set.mem_Ioc] at y b
  rw [abs_le] at hw
  split_ifs <;> omega
end Moulin.Proof.Up.KeyReal
