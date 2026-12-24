import Rime.Mldsa87.Witness.Live.KeyWin
import Rime.Witness.Live.SignFlip
open Common
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime
open Rime.Live.Sign (byte take_const)
set_option maxRecDepth 100000
def shiftPair : Bytes := [255, 255, 7, 0, 128]
def shiftZ : Bytes := shiftPair ++ (List.replicate 127 [0, 0, 8, 0, 128]).flatten ++ shiftPair ++
  (List.replicate 767 [0, 0, 8, 0, 128]).flatten
theorem shiftZ_length : shiftZ.length = 4480 := by decide +kernel
theorem shiftZ_value : Nat.ofDigits 256 (shiftZ.map Fin.val) = (2 ^ 35840 - 1) / (2 ^ 20 - 1) * 2 ^ 19 - 1 - 2 ^ 5120 := by
  decide +kernel
theorem unpack_shiftZ : Strong.unpackZ shiftZ = shiftOf 0 := by
  funext i
  rw [Strong.unpackZ, shiftZ_value]
  revert i
  decide +kernel
def oneHint : Bytes := List.replicate 75 0 ++ List.replicate 8 1
theorem oneHint_getD (j : ℕ) : oneHint.getD j 0 = if 75 ≤ j ∧ j < 83 then 1 else 0 := by
  unfold oneHint
  rw [List.getD_eq_getElem?_getD]
  by_cases h : j < 75
  · rw [List.getElem?_append_left (by simp [h]), List.getElem?_replicate, if_pos h, if_neg (by omega)]; rfl
  · by_cases h' : j < 83
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate, if_pos (by simp; omega), if_pos (by omega)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), if_neg (by omega)]; rfl
theorem val_ite (p : Prop) [Decidable p] : ((if p then 1 else 0 : Fin 256)).val = if p then 1 else 0 := by split <;> rfl
theorem unpack_oneHint : Strong.unpackH oneHint = some fun c => decide (c = 0) := by
  unfold Strong.unpackH
  simp only [oneHint_getD, val_ite]
  rw [if_pos]
  · refine congrArg some (funext fun c => decide_eq_decide.2 ?_)
    have hm := c.modNat.2; have hd := c.divNat.2
    have hc : c.val = c.divNat.val * 256 + c.modNat.val := by simp [Fin.divNat, Fin.modNat]; omega
    constructor
    · rintro ⟨j, a, l, e⟩
      refine Fin.ext ?_
      split_ifs at a l e <;> simp only [Fin.val_zero] <;> omega
    · rintro rfl
      exact ⟨0, by simp, by simp [Fin.divNat], by simp [Fin.modNat]⟩
  · refine ⟨fun i hi => ?_, fun i hi j a l => ?_, fun j a l => ?_⟩
    · interval_cases i <;> decide
    · interval_cases i <;> simp at a l <;> omega
    · simp at a; rw [if_neg (by omega)]
theorem encode_of {z : Vec 7 Fq} {η : Vec 8 Bool} (Z H : Bytes) (lz : Z.length = 4480) (lh : H.length = 83)
    (dz : Strong.unpackZ Z = z) (dh : Strong.unpackH H = some η) (b : Bool) :
    Strong.sigDecode (List.replicate 64 (byte b) ++ (Z ++ H)) = some ⟨List.replicate 64 (byte b), z, η⟩ := by
  have hc : (List.replicate 64 (byte b)).length = 64 := List.length_replicate
  have d : (List.replicate 64 (byte b) ++ (Z ++ H)).drop 4544 = H := by
    rw [← List.append_assoc]; exact List.drop_left' (by rw [List.length_append, hc, lz])
  rw [Strong.sigDecode_form, if_pos (by simp [lz, lh]), d, dh, List.take_left' hc, List.drop_left' hc, List.take_left' lz, dz]; rfl
theorem no_hint : Strong.unpackH (List.replicate 83 0) = some fun _ => false := by
  simp [-List.reduceReplicate, Strong.unpackH]
theorem encoded_zero (b : Bool) : ∃ y, Strong.sigDecode y = some ⟨List.replicate 64 (byte b), 0, fun _ => false⟩ :=
  ⟨_, encode_of _ _ Live.zeroZ_length (by simp) Live.unpack_zeroZ no_hint b⟩
theorem encoded_shift (b : Bool) : ∃ y, Strong.sigDecode y = some ⟨List.replicate 64 (byte b), shiftOf 0, fun _ => false⟩ :=
  ⟨_, encode_of _ _ shiftZ_length (by simp) unpack_shiftZ no_hint b⟩
theorem encoded_hint (b : Bool) : ∃ y, Strong.sigDecode y = some ⟨List.replicate 64 (byte b), 0, fun c => decide (c = 0)⟩ :=
  ⟨_, encode_of _ _ Live.zeroZ_length (by simp [oneHint]) Live.unpack_zeroZ unpack_oneHint b⟩
theorem w1Encode_inj {w w' : Vec 8 (ZMod 16)} (h : w1Encode w = w1Encode w') : w = w' :=
  funext fun i => ZMod.val_injective _ (congrFun (bitPack_inj (by decide) (fun i => ZMod.val_lt (w i))
    (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))) i)
end Rime.Mldsa87.MaskedForm.Witness
