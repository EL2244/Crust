import Graupel.Proof.GMixPlan
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel (Site)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

theorem card_co : Fintype.card Co = 20480 := Mask.σm_shipped.1
theorem near : Rejection.Abstract.NearUniform signLaw := Mask.σm_shipped.2

theorem duo_mask (m : Fin 7 × Fin 12 × Bool) : duo (.inl m) = (1, maskSpot m.1 m.2.1 m.2.2) := exists_duo.choose_spec m
theorem co_mask (m : Fin 7 × Fin 12 × Bool) : co (.inl m, true) = (3, maskSpot m.1 m.2.1 m.2.2) := by
  show ((⟨2 * (duo (.inl m)).1 + 1, _⟩ : Fin 4), (duo (.inl m)).2) = _
  simp only [duo_mask]; rfl

theorem split_inj : Injective split := by
  rintro (i | i) (j | j) h <;> simp only [split, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
    Fin.coe_divNat, Fin.coe_modNat] at h
  · exact congrArg _ (Fin.ext (by omega))
  · have := i.2; omega
  · have := j.2; omega
  · exact congrArg _ (Fin.ext (by omega))

theorem place_ne (k k' : Fin 7) (j : Fin 11) (i : Fin 12) (c : Bool) : noncePlace k j ≠ (3, (maskSpot k' i c).1) := by
  revert k k' j i c; decide +kernel

theorem slots : Slots := by
  refine ⟨fun k i j h => split_inj ?_, fun k m h => ?_⟩
  · have e := co.symm.injective h
    have : noncePlace k (split i).1 = noncePlace k (split j).1 := Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    exact Prod.ext (congrArg Prod.snd (place_inj (a₁ := (k, _)) (a₂ := (k, _)) this)) (congrArg (·.2.2) e)
  · obtain ⟨i, -, e⟩ := mem_image.1 h
    have e' := (co.symm_apply_eq.1 e).trans (co_mask m)
    exact place_ne k m.1 (split i).1 m.2.1 m.2.2 (Prod.ext (congrArg (·.1) e') (congrArg (·.2.1) e'))

theorem cell_range (φ : ZP) : 0 ≤ quarter φ ∧ quarter φ ≤ 3 := by
  have : φ.valMinAbs.natAbs ≤ 769 / 2 := ZMod.natAbs_valMinAbs_le φ
  unfold quarter; omega
theorem entry_block (φ : Residues) (z : Fin 3) (s : Spot) (i : Fin 8) :
    entry (blockOf φ) z s i = ![step0, step0, step0, step1, step1, step1, quarter, quarter] i (entry φ z s i) := by
  fin_cases i <;> rfl
def signOf (second : Bool) (x : ZP) : ℤ := if second then 1 - 2 * (quarter x % 2) else 1 - 2 * (quarter x / 2)
theorem signOf_val (b : Bool) (x : ZP) : signOf b x = 1 ∨ signOf b x = -1 := by
  have := cell_range x
  unfold signOf; split <;> omega
theorem signs_block (φ : Residues) (w : Fin 4) (s : Spot) :
    signs (blockOf φ) w s = ∏ z, signOf (decide (w.val % 2 = 1)) (entry φ z s ⟨6 + w / 2, by omega⟩) := by
  refine prod_congr rfl fun z _ => ?_
  simp only [entry_block]
  fin_cases w <;> rfl
theorem prod_sign {f : Fin 3 → ℤ} (h : ∀ z, f z = 1 ∨ f z = -1) : ∏ z, f z = 1 ∨ ∏ z, f z = -1 := by
  rw [Fin.prod_univ_three]
  rcases h 0 with a | a <;> rcases h 1 with b | b <;> rcases h 2 with c | c <;> simp [a, b, c]
theorem signs_val (φ : Residues) (w : Fin 4) (s : Spot) : signs (blockOf φ) w s = 1 ∨ signs (blockOf φ) w s = -1 := by
  rw [signs_block]; exact prod_sign fun z => signOf_val _ _

theorem masks : Masks := fun ω k => by
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  show _ = (plus ω.1 3 (maskSpot k i false) != plus ω.1 3 (maskSpot k i true)).toNat
  unfold plus
  rcases signs_val ω.1 3 (maskSpot k i false) with a | a <;> rcases signs_val ω.1 3 (maskSpot k i true) with b | b <;>
    rw [a, b] <;> decide
end Graupel.Proof.Plan
