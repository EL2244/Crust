import Graupel.Proof.GMixLin
import Graupel.Proof.GMixSlots
import Graupel.Proof.GMixTab
open Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel (Site)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

theorem sub_state (ω : Seeds) (i : Co) :
    Mask.sub (state ω).1.1 (fun k => ((state ω).2 k).1) i = plus ω.1 (co i).1 (co i).2 := by
  rcases i with ⟨⟨k, i, c⟩ | p, _ | _⟩
  · rfl
  · rw [co_mask]; cases c <;> rfl
  · rfl
  · rfl
theorem pv_block (φ : Residues) (n : Fin 9) (s : Spot) : arrayW (blockOf φ) n s =
    step0 (entry φ ⟨n % 3, by omega⟩ s ⟨n / 3, by omega⟩) + step1 (entry φ ⟨n % 3, by omega⟩ s ⟨3 + n / 3, by omega⟩) := by
  simp only [arrayW, entry_block]
  fin_cases n <;> rfl
theorem tC_cells (φ : Residues) (n : Fin 9) (s : Spot) : VU.tC (cells φ n s) = arrayW (blockOf φ) n s := by
  rw [pv_block, ← tA_shifted, ← tB_shifted]; rfl
theorem val_state (ω : Seeds) (j : Co) :
    VU.LU.val ((state ω).1.2 j) = (mixInput (blockOf ω.1) (co j).1 (co j).2 : ℝ) / VU.σ := by
  rw [mixInput, ← tC_cells, ← tC_cells]; rfl
theorem sgn_state (ω : Seeds) (i : Co) : sign (Mask.sub (state ω).1.1 fun k => ((state ω).2 k).1) i =
    (signs (blockOf ω.1) (co i).1 (co i).2 : ℝ) := by
  rw [sign, sub_state, plus]
  rcases signs_val ω.1 (co i).1 (co i).2 with a | a <;> rw [a] <;> simp
theorem vector_state (ω : Seeds) (i : Co) : vectorOf (state ω) i = rho / (VU.σ * √20480) *
    (mix (mixInput (blockOf ω.1)) (co i).1 (co i).2 * signs (blockOf ω.1) (co i).1 (co i).2 : ℤ) := by
  show rho * (sign _ i * ∑ j, mixer i j * VU.LU.val ((state ω).1.2 j)) = _
  rw [sgn_state, mixed_sum, ← co.sum_comp]
  simp only [val_state]
  push_cast
  rw [mul_sum, mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show rho * (_ * ((mix (point (co j)) (co i).1 (co i).2 : ℝ) / √20480 * _)) = _
  ring

theorem nonces : Nonces := fun ω k i => by
  have e : flat (nonce (blockOf ω.1) k) i = nonceCoefficient (blockOf ω.1) k (split i).1 (split i).2 := by cases i <;> rfl
  rw [vector_state, e, nonceCoefficient, slot, Equiv.apply_symm_apply]
end Graupel.Proof.Plan
