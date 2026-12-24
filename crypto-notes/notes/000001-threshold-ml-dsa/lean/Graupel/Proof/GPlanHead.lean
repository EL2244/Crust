import Graupel.Proof.GPlanSpec
open Common Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Mldsa.LawG.VG
set_option maxRecDepth 100000

theorem mask_eq (l : ℕ) : planMask l = mask l := by
  simp only [planMask, mask, Nat.shiftRight_eq_div_pow]; rfl
theorem window_eq : ∀ j < 32, planWindow 36052479040 282000000000 7661000000 j = decide (5 ≤ j ∧ j ≤ 25) := by
  decide +kernel
theorem acc_eq (l : Fin P4) (i : Fin (2 ^ signingPlan.maskBits)) : signingPlan.accepts l i = window i (rangeOf l) := by
  show planWindow _ _ _ ((l.val / 769 ^ 3 * 32 / 769 + 32 - i.val / 128) % 32) = _
  rw [window_eq _ (Nat.mod_lt _ (by norm_num)), mul_comm]; rfl
theorem samePlan : SamePlan := ⟨rfl, rfl, rfl, fun l => mask_eq l, acc_eq⟩

theorem tt_pos : (0 : ℤ) < P4 := by decide
theorem residue_cast (a : ℤ) : ((modP4 a).val : ℤ) = a % P4 := Int.toNat_of_nonneg (Int.emod_nonneg a tt_pos.ne')
theorem residue_eq {a b : ℤ} : modP4 a = modP4 b ↔ a % P4 = b % P4 :=
  ⟨fun h => by rw [← residue_cast, ← residue_cast, h], fun h => Fin.ext (congrArg Int.toNat h)⟩
theorem residue_self (l : Fin P4) : modP4 l.val = l :=
  Fin.ext (by exact_mod_cast (residue_cast l.val).trans (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l.2)))
theorem residue_move (l h : Fin P4) (z : ℤ) : l = modP4 (h.val + z) ↔ h = modP4 (l.val - z) := by
  rw [← residue_self l, ← residue_self h, residue_eq, residue_eq, residue_self, residue_self]
  exact ⟨fun e => by rw [Int.sub_emod, e, ← Int.sub_emod, add_sub_cancel_right],
    fun e => by rw [Int.add_emod, e, ← Int.add_emod, sub_add_cancel]⟩

def heads : PMF (Fin P4) := (unif (Fin 346 ⊕ Fin 219 → ZP × ZP)).map fun φ => modP4 (noiseOf fun i => step0 (φ i).1 + step1 (φ i).2)
theorem headLaw_eq (a : ℤ) : noiseChance a = (heads (modP4 a)).toReal := by
  rw [heads, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
theorem headLaw_nonneg (a : ℤ) : 0 ≤ noiseChance a := ENNReal.toReal_nonneg
theorem headLaw_per (a : ℤ) : noiseChance (a + P4) = noiseChance a := by
  rw [headLaw_eq, headLaw_eq, residue_eq.2 (Int.add_emod_right ..)]
theorem headLaw_residue (a : ℤ) : noiseChance (modP4 a).val = noiseChance a := by rw [headLaw_eq, residue_self, headLaw_eq]
theorem headLaw_sum : ∑ l : Fin P4, noiseChance l.val = 1 := by
  simp only [headLaw_eq, residue_self]
  rw [← ENNReal.toReal_sum fun l _ => heads.apply_ne_top l, ← tsum_fintype (L := .unconditional _), heads.tsum_coe,
    ENNReal.toReal_one]
theorem sum_heads (l : Fin P4) (z : ℤ) : ∑ h : Fin P4, noiseChance h.val * (if l = modP4 (h.val + z) then 1 else 0) =
    noiseChance (l.val - z) := by
  simp only [residue_move, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, headLaw_residue]
end Graupel.Proof.Plan
