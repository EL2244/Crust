import OnProgram.Sample
import Routines.Proof.Hint
/-! The signature is revealed and written. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (packRows sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

theorem rowTo_mono (h : Nat → Bool) (st : List Nat × Nat) {j k : Nat} (e : j ≤ k) : (rowTo h st j).2 ≤ (rowTo h st k).2 := by
  induction k with
  | zero => rw [show j = 0 by omega]
  | succ k ih =>
    by_cases c : j = k + 1
    · rw [c]
    · refine Nat.le_trans (ih (by omega)) ?_
      rw [rowTo_succ]; split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
theorem row_end {H : Nat → Nat → Bool} (hw : weight H ≤ 75) {i : Nat} (hi : i < 8) : (rowTo (H i) (packRows H i) 256).2 ≤ 75 := by
  have a := packRows_weight H (i + 1)
  rw [packRows_succ] at a
  have b := Sig.Encode.weightTo_mono H (show i + 1 ≤ 8 by omega)
  simp only [Sig.Encode.weight_to] at hw
  dsimp only at a
  omega
theorem packed_z (zz : Nat → Int) : packed 20 524288 7 zz = Spec.pack 20 1792 fun n => (524288 - zz n).toNat := by
  have := Pm.pack_rows 20 7 fun n => (524288 - zz n).toNat
  rw [show 256 * 7 = 1792 from rfl] at this
  rw [← this, packed, Fips.bitPack_eq]; rfl

theorem finish.spec (sig z h : Vec) (zz : Nat → Int) (H : Nat → Nat → Bool) (hs : sig.size = 4627) (bs : ∀ b ∈ (slice sig 0 64).toList, b < 256) (bz : Bnd z (2 ^ 20))
    (hz : Is z 1792 fun n => (524288 - zz n).toNat) (hh : Is h 2048 fun n => (H (n / 256) (n % 256)).toNat) (hw : weight H ≤ 75) :
    finish.Shows O [] [sig, z, h] fun _ out ms =>
      ms = [.reveal (packed 20 524288 7 zz), .reveal (tab 2048 fun n => (H (n / 256) (n % 256)).toNat)] ∧
      (out 0).toList = sigEncode (slice sig 0 64).toList (rows zz) H := by
  have sz : z.size = 1792 := hz.1
  have sh : h.size = 2048 := hh.1
  have bh : Bnd h 256 := Is.bnd hh (by decide) fun n _ => by cases H (n / 256) (n % 256) <;> decide
  vc_start
  vc
  vc_for n = (packRows H i).2 ∧ n ≤ 75 ∧ (slice sig 4544 83).toList = (packRows H i).1 ∧ slice sig 0 4544 = slice sig₀ 0 4544
  · refine ⟨rfl, by omega, ?_, rfl⟩
    rw [slice_splice_same sz_sig' (by rw [size_splice]; omega), toList_zeros, size_slice (by omega)]; rfl
  · vc_for n = (rowTo (H i) (packRows H i) j).2 ∧ (slice sig 4544 83).toList = (rowTo (H i) (packRows H i) j).1 ∧
      slice sig 0 4544 = slice sig₀ 0 4544
    · exact ⟨inv.1, inv.2.2.1, rfl⟩
    · have e : rd h (256 * i + j) = (H i j).toNat := by
        rw [hh.2 _ (by omega)]
        simp only [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
      have e1 : rd h (256 * i + j) = 1 ↔ H i j = true := by rw [e]; cases H i j <;> decide
      have b1 := rowTo_mono (H i) (packRows H i) (show j + 1 ≤ 256 by omega)
      have b2 := row_end hw hi_i
      have b3 : rd h (256 * i + j) = 1 → n < 75 := fun c => by
        rw [rowTo_succ, if_pos (e1.1 c)] at b1; have := inv.1; dsimp only at b1; omega
      clear e b1 b2
      vc
      · have := b3 hc
        rw [rowTo_succ, if_pos (e1.1 hc), slice_wr_in (by omega) (by omega), toList_wr, inv.2.1, slice_wr_out (by omega),
          Nat.add_sub_cancel_left, hn, inv.1]
        exact ⟨rfl, rfl, inv.2.2⟩
      · rw [rowTo_succ, if_neg fun c => hc (e1.2 c)]
        exact inv
    · have b2 := row_end hw hi_i
      rw [← inv.1] at b2
      vc
      rw [packRows_succ, slice_wr_in (by omega) (by omega), toList_wr, inv.2.1, slice_wr_out (by omega),
        show 4619 + i - 4544 = 75 + i by omega, ← inv.1]
      exact ⟨rfl, b2, rfl, inv.2.2.trans inv_0.2.2.2⟩
  · vc
    have e : b.toList = Spec.pack 20 1792 fun n => (524288 - zz n).toNat := by rw [h_pack, sz]; exact Pm.pack_congr hz.2
    refine ⟨by rw [packed_z, e, Is.toList hh]; rfl, ?_⟩
    rw [toList_split (n := 4544) (m := 83) sz_sig, inv.2.2.1, inv.2.2.2, slice_splice_out (by omega),
      show 4544 = 64 + 4480 from rfl, toList_slice_add, slice_splice_out (by omega), slice_splice_same sz_b (by omega), e,
      Pm.sigEncode_eq (by rw [length_toList', size_slice (by omega)]) bs _ hw, List.append_assoc]
    refine congrArg _ (congrArg (· ++ _) (Pm.pack_congr fun n _ => ?_))
    rw [rows, Nat.div_add_mod]
end MlDsa.PCode
