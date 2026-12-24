import SpongeProg.Code
import SpongeProg.Refines
import SpongeProg.Near
import Sponge.OKemSpec
import MoulinProg.SFirstA1
/-! Lengths, bytes and parts of the keys of ML-KEM over its oracle. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.Moulin.Ora
variable [Kit]

theorem Kem.length_ek (seed : Bytes) : (keyGen seed).1.length = 1184 := Kem.Ora.length_ek _
theorem Kem.length_dk {seed : Bytes} (h : seed.length = 64) : (keyGen seed).2.length = 2400 := Kem.Ora.length_dk h
theorem Kem.dk_bytes {seed : Bytes} (h : IsBytes seed) : IsBytes (keyGen seed).2 := Kem.Ora.dk_bytes h
theorem Kem.dk_eq (seed : Bytes) :
    (keyGen seed).2 = Kem.Ora.secret Kit.O seed ++ (keyGen seed).1 ++ Kem.Ora.H Kit.O (keyGen seed).1 ++ seed.drop 32 := Kem.Ora.dk_eq _
theorem Kem.length_secret (seed : Bytes) : (Kem.Ora.secret Kit.O seed).length = 1152 := Kem.Ora.length_secret _
theorem Kem.length_H (x : Bytes) : (Kem.Ora.H Kit.O x).length = 32 := Kem.Ora.length_H _
theorem dec_near {O : Oracle} (hN : Near O) {s z ek c : Vec} (h1 : s.size = 1152) (h2 : z.size = 32) (h3 : ek.size = 1184) (h4 : c.size = 1088)
    (b1 : Bnd s 256) (b2 : Bnd z 256) (b3 : Bnd ek 256) (b4 : Bnd c 256) :
    Kem.Ora.decaps O (s.toList ++ ek.toList ++ Kem.Ora.H O ek.toList ++ z.toList) c.toList =
      bytesOf (decK (s.toList ++ ek.toList ++ Kem.Ora.H Kit.O ek.toList ++ z.toList) c.toList) := by
  have o : ∀ {a : Vec} {n}, a.size = n → Bnd a 256 → Octs n a.toList := fun h b => ⟨length_toList'.trans h, fun _ x => b.mem x⟩
  rw [H_near hN (o h3 b3), decaps_near hN ⟨by simp only [List.length_append, length_toList', Kem.length_H, h1, h2, h3], Kem.bytes_append
    (Kem.bytes_append (Kem.bytes_append (o h1 b1).2 (o h3 b3).2) (Kem.Ora.H_bytes _)) (o h2 b2).2⟩ (o h4 b4)]
  refine (First.key32_bytes ?_ ?_).symm <;> simp only [Kem.Ora.decaps_parts] <;> split
  · simp [Kem.Ora.length_G]
  · exact Kem.Ora.length_sha ..
  · exact Kem.bytes_take (Kem.Ora.G_bytes _) _
  · exact Kem.Ora.sha_bytes _ _ _ _
end Threshold.JPf.Ora
