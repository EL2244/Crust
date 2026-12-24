import Kem.ProofB
import Sponge.OKemMath
import Sponge.OKemProofA
/-! Contracts of the samplers. -/
namespace Threshold.KCode.Ora
open Threshold.Lang Threshold.Code
open Threshold.Kem.Ora
open Threshold.Kem hiding G G_bytes H H_bytes J PRF XOF cipher_bytes decaps dk_bytes dk_eq ek_bytes ek_rho ek_take encaps encaps_eq decaps_parts encrypt encrypt_bytes encrypt_eq keyGen keyGen_eq samples key_bytes length_G length_H length_cipher length_dk length_ek length_encrypt length_key length_rho length_secret length_sha matrix noise noise_poly rho rho_take sampleNTT sample_poly secret secret_bytes secret_take sha sha_bytes
open Sig.Encode (simpleBitUnpack)
variable (O : Oracle)

theorem sample_eq (s : Bytes) : sampleNTT O s = poly ((kept (simpleBitUnpack 12 (XOF O s)) 560).getD · 0) := by rw [sampleNTT, kept]
theorem sample_does (x y : Nat) (a rho : Vec) (sa : a.size = 256) (sr : rho.size = 32) (hx : x < 256) (hy : y < 256) :
    kem_sample.Does O [x, y] [a, rho] fun _ out => out 0 = sampleNTT O (rho.toList ++ [x, y]) := by
  vc_start
  vc
  have e : s.toList = XOF O (rho.toList ++ [x, y]) := by
    rw [h_kem_sha.1, size_zeros, two_toList size_zeros]; rfl
  have u : ∀ t, t < 560 → rd v t = simpleBitUnpack 12 (XOF O (rho.toList ++ [x, y])) t := fun t ht => by
    rw [h_unpack.1.2 t (by rw [size_zeros]; exact ht), e, Spec.unpack_bits]; rfl
  generalize hF : simpleBitUnpack 12 (XOF O (rho.toList ++ [x, y])) = F at u
  vc_for n ≤ 256 ∧ n ≤ (kept F t).length ∧ (n = 256 ∨ n = (kept F t).length) ∧ ∀ k, k < n → rd a k = (kept F t).getD k 0
  · simp [kept, *]
  · have ut := u t hi_t
    vc
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      rw [kept_succ, ← ut, if_pos hc.1, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
      rw [getD_snoc, rd_wr]
      by_cases e : k = n_0
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]; exact i4 k (by omega)
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      rw [kept_succ, ← ut]
      split
      · rw [List.length_append, List.length_singleton]
        refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
        rw [getD_snoc, if_neg (by omega)]; exact i4 k hk
      · exact ⟨i1, i2, i3, i4⟩
  · vc
    vc_for (∀ k, k < n → rd a k = rd a₀ k) ∧ ∀ k, n ≤ k → k < j → rd a k = 0
    · exact ⟨fun _ _ => rfl, fun k _ _ => by omega⟩
    · vc
      refine ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩
      · rw [rd_wr_ne (by omega)]; exact inv.1 k hk
      · rw [rd_wr]; split
        · rfl
        · exact inv.2 k h1 (by omega)
    · vc
      obtain ⟨i1, i2, i3, i4⟩ := inv_0
      rw [sample_eq, hF]
      refine eq_poly sz_a fun k hk => ?_
      rw [Nat.mod_eq_of_lt (kept_lt ..)]
      by_cases c : k < n
      · rw [inv.1 k c, i4 k c]
      · rw [inv.2 k (by omega) hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! The same with bounds. -/
theorem kem_noise.spec (b : Nat) (a s : Vec) (sa : a.size = 256) (ss : s.size = 32) (hb : b < 256) :
    kem_noise.Does O [b] [a, s] fun _ out => out 0 = noise O s.toList b ∧ Bnd (out 0) 3329 :=
  bounded O (noise_does O b a s sa ss hb) (noise_poly ..)
theorem kem_sample.spec (x y : Nat) (a rho : Vec) (sa : a.size = 256) (sr : rho.size = 32) (hx : x < 256) (hy : y < 256) :
    kem_sample.Does O [x, y] [a, rho] fun _ out => out 0 = sampleNTT O (rho.toList ++ [x, y]) := sample_does O x y a rho sa sr hx hy
end Threshold.KCode.Ora
