import Kem.Facts
import Sponge.OKemTwin
/-! Lengths, bytes and the parts of the keys. -/
namespace Threshold.Kem.Ora
open Threshold.Lang
open Sig.Encode (simpleBitPack simpleBitUnpack)

/-- The seed of the matrix, and the encoded secret vector. -/
def rho (O : Oracle) (seed : Bytes) : Bytes := (G O (seed.take 32 ++ [4])).take 32
def secret (O : Oracle) (seed : Bytes) : Bytes := cat fun i => encode (ntt (noise O ((G O (seed.take 32 ++ [4])).drop 32) i))

variable {O : Oracle}
theorem length_sha (r d n : Nat) (M : Bytes) : (sha O r d n M).length = n := length_stream ..
theorem sha_bytes (r d n : Nat) (M : Bytes) : IsBytes (sha O r d n M) := stream_lt _ _ _ _
theorem length_H (M : Bytes) : (H O M).length = 32 := length_sha ..
theorem length_G (M : Bytes) : (G O M).length = 64 := length_sha ..
theorem H_bytes (M : Bytes) : IsBytes (H O M) := sha_bytes _ _ _ _
theorem G_bytes (M : Bytes) : IsBytes (G O M) := sha_bytes _ _ _ _

theorem length_rho (seed : Bytes) : (rho O seed).length = 32 := by simp [rho, length_G]
theorem length_secret (seed : Bytes) : (secret O seed).length = 1536 := length_cat fun _ => length_encode _
theorem secret_bytes (seed : Bytes) : IsBytes (secret O seed) := cat_bytes fun _ => encode_bytes _
theorem length_ek (seed : Bytes) : (keyGen O seed).1.length = 1568 := by
  simp only [keyGen_eq, List.length_append, length_cat fun _ => length_encode _, List.length_take, length_G]; rfl
theorem ek_bytes (seed : Bytes) : IsBytes (keyGen O seed).1 := by
  rw [keyGen_eq]
  exact bytes_append (cat_bytes fun _ => encode_bytes _) (bytes_take (G_bytes _) _)
/-- The parts of dk. -/
theorem dk_eq (seed : Bytes) :
    (keyGen O seed).2 = secret O seed ++ (keyGen O seed).1 ++ H O (keyGen O seed).1 ++ seed.drop 32 := by rw [keyGen_eq]; rfl
theorem length_dk {seed : Bytes} (h : seed.length = 64) : (keyGen O seed).2.length = 3168 := by
  simp only [dk_eq, List.length_append, length_secret, length_ek, length_H, List.length_drop, h]
theorem dk_bytes {seed : Bytes} (h : IsBytes seed) : IsBytes (keyGen O seed).2 := dk_eq seed ▸
  bytes_append (bytes_append (bytes_append (secret_bytes _) (ek_bytes _)) (H_bytes _)) (bytes_drop h _)
/-- The last 32 bytes of ek are rho. -/
theorem ek_rho (seed : Bytes) : (keyGen O seed).1.drop 1536 = rho O seed := by
  rw [keyGen_eq]
  exact List.drop_left' (length_cat fun _ => length_encode _)
theorem ek_take (seed : Bytes) : (keyGen O (seed.take 32)).1 = (keyGen O seed).1 := by simp only [keyGen_eq, List.take_take, Nat.min_self]
theorem secret_take (seed : Bytes) : secret O (seed.take 32) = secret O seed := by simp only [secret, List.take_take, Nat.min_self]
theorem rho_take (seed : Bytes) : rho O (seed.take 32) = rho O seed := by simp only [rho, List.take_take, Nat.min_self]

theorem length_encrypt (ek m r : Bytes) : (encrypt O ek m r).length = 1568 := by
  simp only [encrypt, List.length_append, length_cat fun _ => length_compress 11 _, length_compress]
theorem encrypt_bytes (ek m r : Bytes) : IsBytes (encrypt O ek m r) :=
  bytes_append (cat_bytes fun _ => compress_bytes _ _) (compress_bytes _ _)
theorem length_key (ek m : Bytes) : (encaps O ek m).1.length = 32 := by simp [encaps_eq, length_G]
theorem key_bytes (ek m : Bytes) : IsBytes (encaps O ek m).1 := by rw [encaps_eq]; exact bytes_take (G_bytes _) _
theorem length_cipher (ek m : Bytes) : (encaps O ek m).2.length = 1568 := by rw [encaps_eq]; exact length_encrypt ..
theorem cipher_bytes (ek m : Bytes) : IsBytes (encaps O ek m).2 := by rw [encaps_eq]; exact encrypt_bytes _ _ _

end Threshold.Kem.Ora
