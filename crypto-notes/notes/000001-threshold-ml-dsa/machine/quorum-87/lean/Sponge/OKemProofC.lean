import Kem.ProofC
import Sponge.OKemProofB
/-! Contracts of the procedures on vectors. -/
namespace Threshold.KCode.Ora
open Threshold.Lang Threshold.Code
open Threshold.Kem.Ora
open Threshold.Kem hiding G G_bytes H H_bytes J PRF XOF cipher_bytes decaps dk_bytes dk_eq ek_bytes ek_rho ek_take encaps encaps_eq decaps_parts encrypt encrypt_bytes encrypt_eq keyGen keyGen_eq samples key_bytes length_G length_H length_cipher length_dk length_ek length_encrypt length_key length_rho length_secret length_sha matrix noise noise_poly rho rho_take sampleNTT sample_poly secret secret_bytes secret_take sha sha_bytes
open Sig.Encode (simpleBitUnpack)
variable (O : Oracle)

theorem kem_secret.spec (y s : Vec) (sy : y.size = 1024) (ss : s.size = 32) :
    kem_secret.Does O [] [y, s] fun _ out => Rows (out 0) (fun i => ntt (noise O s.toList i)) 4 := by
  vc_start
  vc_for Rows y (fun i => ntt (noise O s.toList i)) i
  · exact nofun
  · vc
    rw [splice_splice_same (by omega)]
    exact inv.step hi_i sz_y (by rw [h_kem_ntt.1, h_kem_noise.1]) (ntt_poly _)
  · vc; exact inv

theorem kem_encrypt.spec (c ek m r : Vec) (h1 : c.size = 1568) (h3 : ek.size = 1568) (h4 : m.size = 32) (h5 : r.size = 32)
    (b3 : Bnd ek 256) (b4 : Bnd m 256) :
    kem_encrypt.Does O [] [c, ek, m, r] fun _ out => (out 0).toList = encrypt O ek.toList m.toList r.toList := by
  vc_start
  vc_step 1
  have Y := h_kem_secret
  have bY := Y.bnd sz_y
  have ρ : (slice ek 1536 32).toList = ek.toList.drop 1536 := by
    rw [toList_slice, List.take_of_length_le (by simp; omega)]
  vc_for Cuts c 352 (fun i => compress 11 (add (nttInv (dot (matrix O (ek.toList.drop 1536) · i) fun i => ntt (noise O r.toList i)))
    (noise O r.toList (4 + i)))) i
  · exact nofun
  · vc_for Rows A (matrix O (ek.toList.drop 1536) · i) j
    · exact nofun
    · vc
      exact inv.step hi_j sz_A (by rw [h_kem_sample, ρ]; rfl) (sample_poly _)
    · have bA := inv.bnd sz_A
      vc
      refine inv_0.step (by omega) sz_c' ?_
      rw [h_kem_compress, h_kem_add.1, h_kem_noise.1, h_kem_intt.1, h_kem_dot.1, dot_congr inv.eq Y.eq]
  · vc_step 1
    have D := h_kem_decode
    have bD := D.bnd sz_A
    vc
    have cut : ∀ i, i < 4 → part A i = decode (ek.toList.drop (384 * i)) := fun i hi => by
      rw [D.eq i hi, toList_slice_zero, List.drop_take, decode_cut _ (by omega)]
    rw [toList_tail (by omega), show 1408 = 4 * 352 from rfl, inv.all, h_kem_compress, h_kem_add.1, h_kem_decompress.1,
      h_kem_add_0.1, h_kem_noise.1, h_kem_intt.1, h_kem_dot.1, dot_congr cut Y.eq, encrypt]

end Threshold.KCode.Ora
