import Kem.Spec
/-! Keys from keyGen pass the test of Section 7.2. -/
namespace Threshold.Kem
open Threshold.Lang Threshold.KCode

theorem decode_encode {p : Poly} (h : ∃ f, p = poly f) (r : Bytes) : decode (encode p ++ r) = p := by
  have s := of_poly h
  rw [← decode_cut (m := 384) _ (Nat.le_refl _), List.take_left' (length_encode p)]
  refine (eq_poly s.1 fun j hj => ?_).symm
  have := s.2 j
  rw [bitUnpack_eq, encode, bitPack_eq, Pm.unpack_pack (by decide) hj, get_eq]; omega
theorem check_cat {t : Nat → Poly} (h : ∀ i, ∃ f, t i = poly f) {r : Bytes} (hr : r.length = 32) :
    checkKey (cat (fun i => encode (t i)) ++ r) = true := by
  have l := length_cat (f := fun i => encode (t i)) fun _ => length_encode _
  have e0 : decode ((cat (fun i => encode (t i)) ++ r).drop (384 * 0)) = t 0 := by
    rw [cat, List.append_assoc, List.append_assoc, List.append_assoc, Nat.mul_zero, List.drop_zero]; exact decode_encode (h 0) _
  have e1 : decode ((cat (fun i => encode (t i)) ++ r).drop (384 * 1)) = t 1 := by
    rw [cat, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' (length_encode _)]; exact decode_encode (h 1) _
  have e2 : decode ((cat (fun i => encode (t i)) ++ r).drop (384 * 2)) = t 2 := by
    rw [cat, List.append_assoc, List.append_assoc, List.drop_left' (by simp [length_encode])]; exact decode_encode (h 2) _
  have e3 : decode ((cat (fun i => encode (t i)) ++ r).drop (384 * 3)) = t 3 := by
    rw [cat, List.append_assoc, List.drop_left' (by simp [length_encode])]; exact decode_encode (h 3) _
  rw [checkKey_eq (by rw [List.take_left' l]; exact cat_bytes fun _ => encode_bytes _)]
  refine decide_eq_true ⟨by rw [List.length_append, l, hr], ?_⟩
  rw [List.take_left' l, cat, e0, e1, e2, e3, cat]
theorem check_keyGen (seed : Bytes) : checkKey (keyGen seed).1 = true :=
  keyGen_eq seed ▸ check_cat (fun _ => add_poly ..) (length_rho seed)
end Threshold.Kem
