import Kem.Twin
import Prog.Math.Pack
import Lang.KeccakMath
import Lang.ArraysMore
/-! Lengths, bytes and the parts of the keys. -/
namespace Threshold.Kem
open Threshold.Lang
open Sig.Encode (simpleBitPack simpleBitUnpack)

/-- The seed of the matrix, and the encoded secret vector. -/
def rho (seed : Bytes) : Bytes := (G (seed.take 32 ++ [4])).take 32
def secret (seed : Bytes) : Bytes := cat fun i => encode (ntt (noise ((G (seed.take 32 ++ [4])).drop 32) i))

theorem length_sha (r d n : Nat) (M : Bytes) : (sha r d n M).length = n := by simp [sha]
theorem sha_bytes (r d n : Nat) (M : Bytes) : IsBytes (sha r d n M) := fun x hx => by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (by decide)
theorem length_H (M : Bytes) : (H M).length = 32 := length_sha ..
theorem length_G (M : Bytes) : (G M).length = 64 := length_sha ..
theorem length_J (M : Bytes) : (J M).length = 32 := length_sha ..
theorem H_bytes (M : Bytes) : IsBytes (H M) := sha_bytes _ _ _ _
theorem G_bytes (M : Bytes) : IsBytes (G M) := sha_bytes _ _ _ _
theorem J_bytes (M : Bytes) : IsBytes (J M) := sha_bytes _ _ _ _

theorem bytes_append {a b : Bytes} (ha : IsBytes a) (hb : IsBytes b) : IsBytes (a ++ b) := fun x hx =>
  (List.mem_append.1 hx).elim (ha x) (hb x)
theorem bytes_take {a : Bytes} (ha : IsBytes a) (n : Nat) : IsBytes (a.take n) := fun x hx => ha x (List.mem_of_mem_take hx)
theorem bytes_drop {a : Bytes} (ha : IsBytes a) (n : Nat) : IsBytes (a.drop n) := fun x hx => ha x (List.mem_of_mem_drop hx)
theorem cat_bytes {f : Nat → Bytes} (h : ∀ i, IsBytes (f i)) : IsBytes (cat f) := bytes_append (bytes_append (bytes_append (h 0) (h 1)) (h 2)) (h 3)
theorem length_cat {f : Nat → Bytes} {n : Nat} (h : ∀ i, (f i).length = n) : (cat f).length = 4 * n := by
  simp only [cat, List.length_append, h]; omega

theorem bitPack_eq (c : Nat) (f : Nat → Nat) : simpleBitPack c f = Spec.pack c 256 f := (OnLists.pack_eq ..).symm
theorem bitUnpack_eq (c : Nat) (b : Bytes) (i : Nat) : simpleBitUnpack c b i = Spec.unpack c b 0 i := (Spec.unpack_bits c b 0 i).symm
theorem length_bitPack (c : Nat) (f : Nat → Nat) : (simpleBitPack c f).length = 32 * c := by
  rw [bitPack_eq, Pm.length_pack (by omega)]; omega
theorem length_encode (f : Poly) : (encode f).length = 384 := length_bitPack ..
theorem length_compress (d : Nat) (f : Poly) : (compress d f).length = 32 * d := length_bitPack ..
theorem encode_bytes (f : Poly) : IsBytes (encode f) := Sig.Encode.simpleBitPack_lt _ _
theorem compress_bytes (d : Nat) (f : Poly) : IsBytes (compress d f) := Sig.Encode.simpleBitPack_lt _ _

theorem length_rho (seed : Bytes) : (rho seed).length = 32 := by simp [rho, length_G]
theorem length_secret (seed : Bytes) : (secret seed).length = 1536 := length_cat fun _ => length_encode _
theorem secret_bytes (seed : Bytes) : IsBytes (secret seed) := cat_bytes fun _ => encode_bytes _
theorem length_ek (seed : Bytes) : (keyGen seed).1.length = 1568 := by
  simp only [keyGen_eq, List.length_append, length_cat fun _ => length_encode _, List.length_take, length_G]; rfl
theorem ek_bytes (seed : Bytes) : IsBytes (keyGen seed).1 := by
  rw [keyGen_eq]
  exact bytes_append (cat_bytes fun _ => encode_bytes _) (bytes_take (G_bytes _) _)
/-- The parts of dk. -/
theorem dk_eq (seed : Bytes) :
    (keyGen seed).2 = secret seed ++ (keyGen seed).1 ++ H (keyGen seed).1 ++ seed.drop 32 := by rw [keyGen_eq]; rfl
theorem length_dk {seed : Bytes} (h : seed.length = 64) : (keyGen seed).2.length = 3168 := by
  simp only [dk_eq, List.length_append, length_secret, length_ek, length_H, List.length_drop, h]
theorem dk_bytes {seed : Bytes} (h : IsBytes seed) : IsBytes (keyGen seed).2 := dk_eq seed ▸
  bytes_append (bytes_append (bytes_append (secret_bytes _) (ek_bytes _)) (H_bytes _)) (bytes_drop h _)
/-- The last 32 bytes of ek are rho. -/
theorem ek_rho (seed : Bytes) : (keyGen seed).1.drop 1536 = rho seed := by
  rw [keyGen_eq]
  exact List.drop_left' (length_cat fun _ => length_encode _)
theorem ek_take (seed : Bytes) : (keyGen (seed.take 32)).1 = (keyGen seed).1 := by simp only [keyGen_eq, List.take_take, Nat.min_self]
theorem secret_take (seed : Bytes) : secret (seed.take 32) = secret seed := by simp only [secret, List.take_take, Nat.min_self]
theorem rho_take (seed : Bytes) : rho (seed.take 32) = rho seed := by simp only [rho, List.take_take, Nat.min_self]

theorem length_encrypt (ek m r : Bytes) : (encrypt ek m r).length = 1568 := by
  simp only [encrypt, List.length_append, length_cat fun _ => length_compress 11 _, length_compress]
theorem encrypt_bytes (ek m r : Bytes) : IsBytes (encrypt ek m r) :=
  bytes_append (cat_bytes fun _ => compress_bytes _ _) (compress_bytes _ _)
theorem length_decrypt (dk c : Bytes) : (decrypt dk c).length = 32 := by rw [decrypt_eq]; exact length_compress ..
theorem length_key (ek m : Bytes) : (encaps ek m).1.length = 32 := by simp [encaps_eq, length_G]
theorem key_bytes (ek m : Bytes) : IsBytes (encaps ek m).1 := by rw [encaps_eq]; exact bytes_take (G_bytes _) _
theorem length_cipher (ek m : Bytes) : (encaps ek m).2.length = 1568 := by rw [encaps_eq]; exact length_encrypt ..
theorem cipher_bytes (ek m : Bytes) : IsBytes (encaps ek m).2 := by rw [encaps_eq]; exact encrypt_bytes _ _ _
theorem length_decaps (dk c : Bytes) : (decaps dk c).length = 32 := by
  simp only [decaps_parts]; split
  · simp [length_G]
  · exact length_J _
theorem decaps_bytes (dk c : Bytes) : IsBytes (decaps dk c) := by
  simp only [decaps_parts]; split
  · exact bytes_take (G_bytes _) _
  · exact J_bytes _

/-! Polynomials as arrays. -/
theorem get_eq (a : Poly) (j : Nat) : a[j]! = rd a j := by simp [rd, Array.getElem!_eq_getD]
theorem size_poly (f : Nat → Nat) : (poly f).size = 256 := Array.size_ofFn
theorem rd_poly (f : Nat → Nat) {j : Nat} (h : j < 256) : rd (poly f) j = f j % 3329 := by
  rw [rd_of_lt (by rw [size_poly]; exact h)]; simp [poly, q]
theorem poly_bnd (f : Nat → Nat) : Bnd (poly f) 3329 := Bnd.of_lt (by decide) fun j hj => by
  rw [rd_poly f (size_poly f ▸ hj)]; exact Nat.mod_lt _ (by decide)
theorem eq_poly {a : Vec} {f : Nat → Nat} (hs : a.size = 256) (h : ∀ j, j < 256 → rd a j = f j % 3329) : a = poly f :=
  vec_ext (by rw [hs, size_poly]) fun j hj => by rw [h j (hs ▸ hj), rd_poly f (hs ▸ hj)]
theorem poly_congr {f g : Nat → Nat} (h : ∀ j, j < 256 → f j % 3329 = g j % 3329) : poly f = poly g :=
  eq_poly (size_poly f) fun j hj => by rw [rd_poly f hj, h j hj]
end Threshold.Kem
