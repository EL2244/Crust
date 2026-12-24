import Flurry.Proof.Base.BaseOra
import Common.Basic
import Common.MLDSA
import Common.Tools.Encoding
import Common.Tools.Challenge
import Common.Tools.Norm
import Common.Tools.Rounding
import Common.Tools.Ring
import Common.Oracle

/-! # The encodings, rounding at 23 bits, and the w1 that Verify recomputes -/

noncomputable section
open Common
namespace Flurry
open ShortLived (enc dec)
namespace Ring
open Classical Finset Function

variable {n : ℕ}

theorem dec_enc_val (w : ℕ) (hw : w < q) :
    (2 * q * (((2 ^ 24 * w + q) / (2 * q) : ℕ) % 2 ^ 23) + 2 ^ 23) / 2 ^ 24 = w := by
  set c := (2 ^ 24 * w + q) / (2 * q) with hc
  have h1 : c * (2 * q) ≤ 2 ^ 24 * w + q := Nat.div_mul_le_self _ _
  have h2 : 2 ^ 24 * w + q < (2 * q) * (c + 1) := by
    rw [hc]; exact Nat.lt_mul_div_succ _ (show 0 < 2 * q by norm_num [q])
  simp only [q] at hw h1 h2 ⊢
  have h3 : c < 2 ^ 23 := by nlinarith
  rw [Nat.mod_eq_of_lt h3]
  refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith

theorem dec_enc (t : Vec 6 Fq) : dec (enc 23 t) = t := by
  funext i
  simp only [ShortLived.dec, enc, ZMod.val_natCast]
  rw [show 2 ^ (23 + 1) = 2 ^ 24 from rfl, dec_enc_val _ (ZMod.val_lt (t i)), ZMod.natCast_zmod_val]

end Ring
open Flurry.Ring

theorem encodings : Encodings := by
  refine ⟨fun w1 => ?_, fun w w' h => ?_, fun k => ?_, fun k k' h => ?_, fun m o hm => ?_, dec_enc⟩
  · rw [w1Encode_form, bitPack_length]
  · have := bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))
    exact funext fun i => ZMod.val_injective _ (congrFun this i)
  · rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack_length]
  · obtain ⟨h1, h2⟩ := List.append_inj ((PK.encode_form _).symm.trans (h.trans (PK.encode_form _))) (by simp)
    refine ⟨List.ofFn_injective h1, funext fun i => Fin.ext ?_⟩
    exact congrFun (bitPack_inj (b := 10) (by norm_num) (fun i => (k.t1 i).isLt) (fun i => (k'.t1 i).isLt) h2) i
  · simp only [take, List.length_take, List.length_ofFn]; omega

theorem solves : Solves := by
  intro A tk z h o c w1
  set t1 : Vec 6 Fq := fun i => ((high tk i).val * 2 ^ 13 : Fq) with ht1
  have h0 : size (centred (scale c (tk - t1))) ≤ 49 * 4096 :=
    size_scale_challenge o (size_le_iff.2 fun i => low_short tk i)
  have e : ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk)) =
      ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t1)) + scale c (tk - t1) := by
    rw [scale_sub]; abel
  rw [e]
  refine (size_add _ _).trans ?_
  have h1 : size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t1))) ≤ 523777 :=
    size_le_iff.2 fun k => useHint_near _ _
  omega

end Flurry
