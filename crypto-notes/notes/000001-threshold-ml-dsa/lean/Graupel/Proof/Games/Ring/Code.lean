import Common.Tools.Encoding
import Graupel.Proof.Games.Plan
open Common

noncomputable section
namespace Graupel.Proof.Games
namespace Ring
open Classical Finset Function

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

theorem dec_enc (t : Vec 6 Fq) : dec (roundTo 23 t) = t := by
  funext i
  simp only [dec, roundTo, ZMod.val_natCast]
  rw [show 2 ^ (23 + 1) = 2 ^ 24 from rfl, dec_enc_val _ (ZMod.val_lt (t i)), ZMod.natCast_zmod_val]

end Ring
open Graupel.Proof.Games.Ring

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

end Graupel.Proof.Games
