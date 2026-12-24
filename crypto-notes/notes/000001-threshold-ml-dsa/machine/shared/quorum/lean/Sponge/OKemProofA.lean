import Kem.ProofA
import Sponge.OKemCode
import Sponge.OKemFacts
/-! Contracts of the hash functions and of the noise. -/
namespace Threshold.KCode.Ora
open Threshold.Lang Threshold.Lang.Kp Threshold.Code
open Threshold.Kem.Ora
open Threshold.Kem hiding G G_bytes H H_bytes J PRF XOF cipher_bytes decaps dk_bytes dk_eq ek_bytes ek_rho ek_take encaps encaps_eq decaps_parts encrypt encrypt_bytes encrypt_eq keyGen keyGen_eq samples key_bytes length_G length_H length_cipher length_dk length_ek length_encrypt length_key length_rho length_secret length_sha matrix noise rho rho_take sampleNTT secret secret_bytes secret_take sha sha_bytes
open Sig.Encode (simpleBitPack simpleBitUnpack)
variable (O : Oracle)

theorem tag_list (v : Nat) : (wr (zeros 169) 168 v).toList = .replicate 168 0 ++ [v] := by
  rw [wr, Array.toList_setIfInBounds]; rfl
theorem kem_ask.spec (t : Nat) (y a b : Vec) (ht : t < 256) : kem_ask.Does O [t] [y, a, b] fun _ out =>
    (out 0).toList = stream O .shake128 (.replicate 168 0 ++ t :: (a.toList ++ b.toList)) y.size ∧ Bnd (out 0) 256 := by
  vc_start
  vc
  exact ⟨by rw [xof_out, tag_list, List.append_assoc]; rfl, bnd_out⟩
theorem kem_sha.spec (r d : Nat) (y a b : Vec)
    (hr : r = 168 ∧ d = 31 ∧ a.size + b.size < 168 ∨ r = 136 ∧ d = 31 ∨ r = 136 ∧ d = 6 ∨ r = 72 ∧ d = 6) :
    kem_sha.Does O [r, d] [y, a, b] fun _ out => (out 0).toList = sha O r d y.size (a.toList ++ b.toList) ∧ Bnd (out 0) 256 := by
  rcases hr with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    vc_start
    vc
  all_goals first
    | omega
    | exact ⟨xof_out, bnd_out⟩
    | exact ⟨h_kem_ask.1.trans (congrArg (stream O _ _) (by omega)), h_kem_ask.2⟩

theorem noise_does (b : Nat) (a s : Vec) (sa : a.size = 256) (ss : s.size = 32) (hb : b < 256) :
    kem_noise.Does O [b] [a, s] fun _ out => out 0 = noise O s.toList b := by
  vc_start
  vc
  have e : t.toList = PRF O s.toList b := by
    rw [h_kem_sha.1, size_zeros]; rfl
  have u := h_unpack
  vc_for Fill a a₀ (fun j => (rd a₀ j % 2 + rd a₀ j / 2 % 2 + 3328 * (rd a₀ j / 4 % 2 + rd a₀ j / 8)) % 3329) j
  · exact Fill.start
  · have b4 := u.2 j; have e := inv.here
    have k : ∀ x, x < 16 → (x % 2 ^ 1 + x / 2 ^ 1 % 2 ^ 1 + 3329 - x / 2 ^ 2 % 2 ^ 1 - x / 2 ^ 3) % 3329 =
        (x % 2 + x / 2 % 2 + 3328 * (x / 4 % 2 + x / 8)) % 3329 := by decide
    vc; exact inv.wr (by omega) (by rw [h_kem_csub, hx, e]; exact k _ b4)
  · vc; exact eq_poly sz_a fun j hj => by rw [inv.on hj, u.1.2 j (by omega), e, Spec.unpack_bits]; rfl

end Threshold.KCode.Ora
