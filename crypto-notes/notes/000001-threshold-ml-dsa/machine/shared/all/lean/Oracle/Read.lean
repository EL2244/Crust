import Oracle.PointA
import Calls.Answers
/-! Reading back what was written: entries of byte lists and packed values. -/
namespace Threshold.Orc
open Threshold.Spec Sig.Encode
open E2E (Y bytesOf ofFin tab Wv)
open E2E.PF (bytesOf_length bytesOf_getD)
open Vecs (cut48)

/-! ### Entries -/
theorem getD_drop (b : Bytes) (o k : Nat) : (b.drop o).getD k 0 = b.getD (o + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_take (b : Bytes) {n k : Nat} (h : k < n) : (b.take n).getD k 0 = b.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, if_true]
theorem getD_append_left {a : Bytes} (b : Bytes) {k : Nat} (h : k < a.length) : (a ++ b).getD k 0 = a.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_append_right (a b : Bytes) (k : Nat) : (a ++ b).getD (a.length + k) 0 = b.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
theorem getD_tab {α : Type} (f : Nat → α) (a : α) {n k : Nat} (h : k < n) : (tab n f).getD k a = f k := by
  simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
theorem ext_getD {a b : Bytes} (hl : a.length = b.length) (h : ∀ k, k < a.length → a.getD k 0 = b.getD k 0) : a = b :=
  List.ext_getElem hl fun k h1 h2 => by
    have := h k h1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] using this
/-! ### Packed values -/
theorem bitsToInt_pad (l : List Nat) (k : Nat) : bitsToInt (l ++ List.replicate k 0) = bitsToInt l := by
  induction l with
  | nil => induction k with
    | zero => rfl
    | succ k ih => show 0 + 2 * bitsToInt ([] ++ List.replicate k 0) = _; rw [ih]; rfl
  | cons a l ih => show a + 2 * bitsToInt (l ++ _) = _; rw [ih]; rfl
theorem bytesToBits_zeros (k : Nat) : bytesToBits (List.replicate k 0) = List.replicate (8 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bytesToBits, List.flatMap_cons, ← bytesToBits, ih, Nat.mul_succ, Nat.add_comm, ← List.replicate_append_replicate]
    rfl
theorem unpack_window {c m i : Nat} (h : (i + 1) * c ≤ 8 * m) (v : Bytes) :
    simpleBitUnpack c v i = simpleBitUnpack c (tab m (v.getD · 0)) i := by
  have ap : ∀ a b : Bytes, bytesToBits (a ++ b) = bytesToBits a ++ bytesToBits b := fun a b => List.flatMap_append
  have ln : ∀ a : Bytes, (bytesToBits a).length = a.length * 8 := fun a =>
    length_flatMap_const _ _ 8 fun _ => length_intToBits _ _
  rw [Nat.succ_mul] at h
  by_cases hm : m ≤ v.length
  · have e : tab m (v.getD · 0) = v.take m :=
      ext_getD (by simp [tab]; omega) fun k hk => by
        have hk' : k < m := by simpa [tab] using hk
        rw [getD_tab _ _ hk', getD_take _ hk']
    have l : (bytesToBits (v.take m)).length = 8 * m := by rw [ln, List.length_take]; omega
    unfold simpleBitUnpack
    rw [e]
    conv => lhs; rw [← List.take_append_drop m v, ap]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · have e : tab m (v.getD · 0) = v ++ List.replicate (m - v.length) 0 :=
      ext_getD (by simp [tab]; omega) fun k hk => by
        have hk' : k < m := by simpa [tab] using hk
        rw [getD_tab _ _ hk']
        by_cases a : k < v.length
        · rw [getD_append_left _ a]
        · obtain ⟨d, rfl⟩ : ∃ d, k = v.length + d := ⟨k - v.length, by omega⟩
          rw [getD_append_right]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.getElem?_eq_none (Nat.le_add_right _ _)]
          split <;> rfl
    unfold simpleBitUnpack
    rw [e, ap, bytesToBits_zeros, List.drop_append, List.take_append, List.drop_replicate, List.take_replicate, bitsToInt_pad]
/-- Value i reads only the first m bytes from its place on. -/
theorem unpack_congr {c m i : Nat} (h : (i + 1) * c ≤ 8 * m) {b b' : Bytes} {o o' : Nat}
    (e : ∀ k, k < m → b.getD (o + k) 0 = b'.getD (o' + k) 0) : unpack c b o i = unpack c b' o' i := by
  rw [unpack_bits, unpack_bits, unpack_window h, unpack_window h (b'.drop o')]
  congr 1
  exact List.map_congr_left fun k hk => by rw [getD_drop, getD_drop, e k (List.mem_range.1 hk)]
theorem unpack_drop (c : Nat) (b : Bytes) (d o i : Nat) : unpack c (b.drop d) o i = unpack c b (d + o) i := by
  unfold unpack; rw [List.drop_drop]
theorem unpack_append_right (c : Nat) (a b : Bytes) (o i : Nat) : unpack c (a ++ b) (a.length + o) i = unpack c b o i := by
  rw [← unpack_drop, List.drop_left]
theorem unpack_field {c n m o i : Nat} (h : n * c = 8 * m) {pre : Bytes} (ho : pre.length = o) (f : Nat → Nat) (post : Bytes)
    (hi : i < n) : unpack c (pre ++ pack c n f ++ post) o i = f i % 2 ^ c := by
  have l : (pack c n f).length = m := by rw [length_pack]; omega
  have b : (i + 1) * c ≤ 8 * m := h ▸ Nat.mul_le_mul_right c hi
  rw [← unpack_pack h f hi, List.append_assoc, ← ho, ← Nat.add_zero pre.length, unpack_append_right]
  exact (unpack_congr (b' := pack c n f) (o' := 0) b fun k hk => getD_append_left _ (by omega)).trans (unpack_bits ..)
end Threshold.Orc
