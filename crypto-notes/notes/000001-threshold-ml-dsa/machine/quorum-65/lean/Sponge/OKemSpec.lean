import Kem.Spec
import Sponge.OKemProofC
/-! The contracts of ML-KEM. -/
namespace Threshold.KCode.Ora
open Threshold.Lang Threshold.Code
open Threshold.Kem.Ora
open Threshold.Kem hiding G G_bytes H H_bytes J PRF XOF cipher_bytes decaps dk_bytes dk_eq ek_bytes ek_rho ek_take encaps encaps_eq decaps_parts encrypt encrypt_bytes encrypt_eq keyGen keyGen_eq samples key_bytes length_G length_H length_cipher length_dk length_ek length_encrypt length_key length_rho length_secret length_sha matrix noise noise_poly rho rho_take sampleNTT sample_poly secret secret_bytes secret_take sha sha_bytes
open Sig.Encode (simpleBitUnpack)
variable (O : Oracle)

theorem kem_gen.spec (ek s d : Vec) (h1 : ek.size = 1184) (h2 : s.size = 1152) (h3 : d.size = 32) :
    kem_gen.Shows O [] [ek, s, d] fun _ out ms => ms = [.reveal (rho O d.toList)] ∧
      (out 0).toList = (keyGen O d.toList).1 ∧ (out 1).toList = secret O d.toList := by
  vc_start
  vc
  have eg : g.toList = G O (d.toList.take 32 ++ [3]) := by
    rw [h_kem_sha.1, size_zeros, one_toList size_zeros, List.take_of_length_le (by simp [h3])]; rfl
  have e1 : (slice g 0 32).toList = rho O d.toList := by rw [toList_slice_zero, eg]; rfl
  have e2 := upper sz_g
  rw [eg] at e2
  have Y := h_kem_secret
  rw [e2] at Y
  have bY := Y.bnd sz_y
  have bY' : Bnd y (2 ^ 12) := bY.mono (by decide)
  vc_for Cuts ek 384 (fun i => encode (add (dot (matrix O (Kem.Ora.rho O d.toList) i) fun i => ntt (noise O ((G O (d.toList.take 32 ++ [3])).drop 32) i))
      (ntt (noise O ((G O (d.toList.take 32 ++ [3])).drop 32) (3 + i))))) i ∧
    Cuts s 384 (fun i => encode (ntt (noise O ((G O (d.toList.take 32 ++ [3])).drop 32) i))) i
  · exact ⟨nofun, nofun⟩
  · vc_for Rows A (matrix O (Kem.Ora.rho O d.toList) i) j
    · exact nofun
    · vc
      exact inv.step hi_j sz_A (by rw [h_kem_sample, e1, matrix]) (sample_poly _)
    · have bA := inv.bnd sz_A
      vc_step 4
      have bw : Bnd w (2 ^ 12) := h_kem_add.2.mono (by decide)
      have sp : (slice y (256 * i) 256).size = 256 := size_slice (by omega)
      vc
      refine ⟨inv_0.1.step (by omega) sz_ek' ?_, inv_0.2.step (by omega) sz_s' ?_⟩
      · rw [h_pack_0, pack_encode sz_w, h_kem_add.1, h_kem_ntt.1, h_kem_noise.1, h_kem_dot.1, dot_congr inv.eq Y.eq, e2]
      · rw [h_pack, pack_encode sp]; exact congrArg encode (Y.eq i hi_i)
  · vc
    refine ⟨by rw [e1], ?_, ?_⟩
    · rw [toList_tail (by rw [size_slice (by omega)]; omega), show 1152 = 3 * 384 from rfl, inv.1.all, e1, keyGen_eq]; rfl
    · rw [secret, ← inv.2.all, List.take_of_length_le (by simp; omega)]
theorem kem_enc.spec (c k ek m : Vec) (h1 : c.size = 1088) (h2 : k.size = 32) (h3 : ek.size = 1184) (h4 : m.size = 32)
    (b3 : Bnd ek 256) (b4 : Bnd m 256) :
    kem_enc.Does O [] [c, k, ek, m] fun _ out =>
      (out 0).toList = (encaps O ek.toList m.toList).2 ∧ (out 1).toList = (encaps O ek.toList m.toList).1 := by
  vc_start
  vc
  have eg : g.toList = G O (m.toList ++ H O ek.toList) := by
    rw [h_kem_sha.1, h_kem_sha_0.1, size_zeros, size_zeros, List.append_nil]; rfl
  rw [h_kem_encrypt, upper sz_g, toList_slice_zero, eg, encaps_eq]
  exact ⟨rfl, rfl⟩
theorem decaps_eq {s ek h : Bytes} (h1 : s.length = 1152) (h2 : ek.length = 1184) (h3 : h.length = 32) (z c : Bytes) :
    decaps O (s ++ ek ++ h ++ z) c = if encrypt O ek (decrypt s c) ((G O (decrypt s c ++ h)).drop 32) = c
      then (G O (decrypt s c ++ h)).take 32 else J O (z ++ c) := by
  have a : decrypt (s ++ ek ++ h ++ z) c = decrypt s c := by rw [List.append_assoc, List.append_assoc, decrypt_append h1]
  have b : ((s ++ ek ++ h ++ z).drop 2336).take 32 = h := by
    rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' h3]
  have d : ((s ++ ek ++ h ++ z).drop 1152).take 1184 = ek := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' h1, List.take_left' h2]
  have e : (s ++ ek ++ h ++ z).drop 2368 = z := List.drop_left' (by simp; omega)
  simp only [decaps_parts, a, b, d, e]
theorem kem_dec.spec (k s z ek c : Vec) (h1 : k.size = 32) (h2 : s.size = 1152) (h3 : z.size = 32) (h4 : ek.size = 1184)
    (h5 : c.size = 1088) (b2 : Bnd s 256) (b4 : Bnd ek 256) (b5 : Bnd c 256) :
    kem_dec.Does O [] [k, s, z, ek, c] fun _ out =>
      (out 0).toList = decaps O (s.toList ++ ek.toList ++ H O ek.toList ++ z.toList) c.toList := by
  vc_start
  vc_step 4
  have bb : Bnd b 256 := bnd_of_bytes (h_kem_encrypt ▸ encrypt_bytes _ _ _)
  vc
  have eg : g.toList = G O (decrypt s.toList c.toList ++ H O ek.toList) := by
    rw [h_kem_sha_1.1, h_kem_sha_0.1, h_kem_decrypt.1, size_zeros, size_zeros, List.append_nil]; rfl
  have ek' : k.toList = J O (z.toList ++ c.toList) := by rw [h_kem_sha.1, h1]; rfl
  have eb : b = c ↔ encrypt O ek.toList (decrypt s.toList c.toList) ((G O (decrypt s.toList c.toList ++ H O ek.toList)).drop 32) = c.toList := by
    rw [← eg, ← upper sz_g, ← h_kem_decrypt.1, ← h_kem_encrypt, Array.toList_inj]
  have bk := h_kem_sha.2
  have bg := h_kem_sha_1.2
  subst h_same
  vc_for Fill k k₀ (fun i => if b = c then rd g i else rd k₀ i) i
  · exact Fill.start
  · have e := inv.here
    have := bk i
    have := bg i
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc
    rw [decaps_eq O (by simp [h2]) (by simp [h4]) (length_H _), ← eg, ← ek']
    have I := inv.is sz_k
    by_cases c' : b = c
    · rw [if_pos (eg ▸ eb.1 c'), ← toList_slice_zero]
      exact congrArg _ (I.eq ⟨size_slice (by omega), fun i hi => by rw [rd_slice_lt hi, Nat.zero_add]; exact (if_pos c').symm⟩)
    · rw [if_neg fun x => c' (eb.2 (eg ▸ x))]
      exact congrArg _ (I.eq ⟨by assumption, fun i hi => (if_neg c').symm⟩)
end Threshold.KCode.Ora
