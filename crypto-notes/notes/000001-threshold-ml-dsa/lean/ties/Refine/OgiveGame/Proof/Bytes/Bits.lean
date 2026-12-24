import Refine.OgiveGame.Statement.Keepers
import Refine.Ogive.Proof.Agrees.Writes
import Refine.Ogive.Proof.Agrees.Pads
/-! # Strings of bits, words and lists as bytes -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function
open Common hiding part
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)
open _root_.Ogive (Bits Hash Key Salt Word Counts Bodies Seats below Resp pack20)
variable {α β : Type} {m n : ℕ}

/-! ## Choice -/
theorem anyOf_spec {p : α → Prop} {x : α} (h : anyOf p = some x) : p x := by
  unfold anyOf at h; split at h
  · exact Option.some.inj h ▸ Exists.choose_spec ‹_›
  · cases h
theorem anyOf_none {p : α → Prop} : anyOf p = none ↔ ∀ x, ¬ p x := by unfold anyOf; split <;> simp_all
theorem anyOf_some {p : α → Prop} {x : α} (h : p x) : ∃ y, anyOf p = some y ∧ p y := ⟨_, dif_pos ⟨x, h⟩, Exists.choose_spec _⟩
theorem anyOf_eq {p : α → Prop} {x : α} (h : p x) (u : ∀ y, p y → y = x) : anyOf p = some x := by
  obtain ⟨y, e, k⟩ := anyOf_some h; rw [e, u y k]

/-! ## Bits -/
theorem two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
@[simp] theorem bits_length (x : Bits n) : (bits x).length = (n + 7) / 8 := by simp [bits]
theorem bitAt_bits (x : Bits n) (e : ℕ) : bitAt (bits x) e = if h : e < n then decide (x ⟨e, h⟩ = 1) else false := by
  rw [bits, bitAt_bitString, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; split <;> rfl
theorem bitAt_bits_fin (x : Bits n) (e : Fin n) : bitAt (bits x) e = decide (x e = 1) := by rw [bitAt_bits, dif_pos e.2]
theorem bits_injective : Injective (bits : Bits n → Bytes) := fun x y h => funext fun e => by
  have := congrArg (bitAt · e) h
  simp only [bitAt_bits_fin] at this
  rcases two_cases (x e) with a | a <;> rcases two_cases (y e) with b | b <;> simp_all
@[simp] theorem bits_inj {x y : Bits n} : bits x = bits y ↔ x = y := bits_injective.eq_iff
theorem xor_length (a b : Bytes) : (xor a b).length = min a.length b.length := by simp [xor]
theorem bitAt_xor {a b : Bytes} (h : a.length = b.length) (e : ℕ) : bitAt (xor a b) e = (bitAt a e ^^ bitAt b e) := by
  by_cases k : e / 8 < a.length
  · have m8 : e % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [bitAt, xor, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem k,
      List.getElem?_eq_getElem (h ▸ k : e / 8 < b.length), Option.getD_some, Fin.val_ofNat]
    exact (Nat.testBit_mod_two_pow _ 8 _).trans (by simp [m8, Nat.testBit_xor])
  · rw [bitAt_high a (by omega), bitAt_high b (by omega), bitAt_high _ (by rw [xor_length]; omega)]; rfl
@[simp] theorem xor_bits (x y : Bits n) : xor (bits x) (bits y) = bits (x + y) := by
  refine bits_ext (by simp [xor_length]) fun e => ?_
  rw [bitAt_xor (by simp), bitAt_bits, bitAt_bits, bitAt_bits]
  split
  · rename_i h
    rcases two_cases (x ⟨e, h⟩) with a | a <;> rcases two_cases (y ⟨e, h⟩) with b | b <;> simp only [Pi.add_apply, a, b] <;> decide
  · rfl
theorem bitAt_zeros (k e : ℕ) : bitAt (zeros k) e = false := by
  simp only [bitAt, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
theorem bits_zero : bits (0 : Bits n) = zeros ((n + 7) / 8) :=
  bits_ext (by simp [zeros]) fun e => by rw [bitAt_zeros, bitAt_bits]; split <;> simp
/-- Each string that holds n bits is the string of a vector. -/
theorem bits_of_holds {b : Bytes} (h : HoldsBits b n) : ∃ x : Bits n, bits x = b :=
  ⟨fun e => if bitAt b e then 1 else 0, bits_ext (by simp [h.1]) fun e => by
    rw [bitAt_bits]; split
    · cases bitAt b e <;> simp
    · rw [h.2 e (by omega)]⟩
theorem bits_surj {b : Bytes} (h : 8 * b.length = n) : ∃ x : Bits n, bits x = b :=
  bits_of_holds ⟨by omega, fun _ he => bitAt_high _ (by omega)⟩
@[simp] theorem hashOf_bits (x : Hash) : hashOf (bits x) = x := by
  rw [hashOf, anyOf_eq (p := (bits · = bits x)) (x := x) rfl fun _ h => bits_injective h]; rfl
theorem bits_hashOf {b : Bytes} (h : b.length = 64) : bits (hashOf b) = b := by
  obtain ⟨x, rfl⟩ := bits_surj (n := 512) (b := b) (by omega); rw [hashOf_bits]
@[simp] theorem nameOf_length (x : Hash) : (nameOf (bits x)).length = 16 := by simp [nameOf]

/-! ## Lists of strings -/
theorem part_ofFn {k : ℕ} (F : Fin m → List α) (h : ∀ l, (F l).length = k) (l : Fin m) : part (List.ofFn F).flatten (k * l) k = F l := by
  have e : List.ofFn F = upTo m fun j => if c : j < m then F ⟨j, c⟩ else [] :=
    List.ext_getElem (by simp [upTo]) fun i a _ => by simp [upTo, show i < m by simpa using a]
  rw [e, part_upTo (fun i hi => by simp [hi, h]) l.2, dif_pos l.2]
theorem flatten_ofFn_length {k : ℕ} (F : Fin m → List α) (h : ∀ l, (F l).length = k) : (List.ofFn F).flatten.length = k * m := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, h, List.sum_ofFn, Nat.mul_comm]
theorem parts_flatten {k : ℕ} : ∀ {m} (b : List α), b.length = k * m → (List.ofFn fun l : Fin m => part b (k * l) k).flatten = b
  | 0, b, h => by simp [List.length_eq_zero_iff.1 h]
  | m + 1, b, h => by
    have := parts_flatten (k := k) (m := m) (b.drop k) (by rw [List.length_drop, h, Nat.mul_succ]; omega)
    rw [List.ofFn_succ, List.flatten_cons]
    simp only [part, List.drop_drop, Fin.val_succ, Nat.mul_succ, Fin.val_zero, Nat.mul_zero, List.drop_zero] at this ⊢
    simp only [Nat.add_comm k] at this
    rw [this, List.take_append_drop]
@[simp] theorem joined_length (x : Fin m → Bits n) : (joined x).length = (n + 7) / 8 * m := flatten_ofFn_length _ fun _ => bits_length _
theorem part_joined {k : ℕ} (x : Fin m → Bits n) (h : n = 8 * k) (l : Fin m) : part (joined x) (k * l) k = bits (x l) :=
  part_ofFn _ (fun _ => by simp; omega) l
theorem joined_injective : Injective (joined : (Fin m → Bits n) → Bytes) := fun x y h => funext fun l => bits_injective <| by
  rw [← part_ofFn (fun l => bits (x l)) (fun _ => bits_length _) l, ← part_ofFn (fun l => bits (y l)) (fun _ => bits_length _) l]
  exact congrArg (part · _ _) h
@[simp] theorem joined_inj {x y : Fin m → Bits n} : joined x = joined y ↔ x = y := joined_injective.eq_iff
theorem joined_surj {k : ℕ} {b : Bytes} (h : n = 8 * k) (hb : b.length = k * m) : ∃ x : Fin m → Bits n, joined x = b := by
  have (l : Fin m) : ∃ x : Bits n, bits x = part b (k * l) k := bits_surj (by
    have : k * l + k ≤ k * m := Nat.mul_le_mul_left k l.2
    simp only [part, List.length_take, List.length_drop]; omega)
  choose x hx using this
  exact ⟨x, by rw [joined]; simp only [hx]; exact parts_flatten b hb⟩
theorem anyOf_joined (x : Fin m → Bits n) : (anyOf (joined · = joined x)).getD 0 = x := by
  rw [anyOf_eq (p := (joined · = joined x)) (x := x) rfl fun _ h => joined_injective h]; rfl
theorem joined_two (x : Fin 2 → Bits n) : joined x = bits (x 0) ++ bits (x 1) := by simp [joined, List.ofFn_succ]
theorem joined_three (x : Fin 3 → Bits n) : joined x = bits (x 0) ++ bits (x 1) ++ bits (x 2) := by simp [joined, List.ofFn_succ]

/-! ## The first entries of a table -/
theorem first_length (x : Fin m → α) (h : n ≤ m) : (first n x).length = n := by simp [first, h]
theorem first_getElem? (x : Fin m → α) (k : Fin m) (h : k.val < n) : (first n x)[k.val]? = some (x k) := by
  simp [first, List.getElem?_take, h]
theorem first_get [Inhabited α] (x : Fin m → α) (k : Fin m) (h : k.val < n) : (first n x)[k.val]! = x k := by
  rw [List.getElem!_eq_getElem?_getD, first_getElem? x k h]; rfl
theorem first_eq_upTo (x : Fin m → α) (d : α) (h : n ≤ m) : first n x = upTo n fun k => if c : k < m then x ⟨k, c⟩ else d :=
  List.ext_getElem (by simp [first, upTo, h]) fun i a _ => by
    have : i < m := by rw [first_length x h] at a; omega
    simp [first, upTo, this]
theorem upTo_eq_first {F : ℕ → α} {x : Fin m → α} (h : n ≤ m) (e : ∀ k : Fin m, k.val < n → F k = x k) : upTo n F = first n x :=
  List.ext_getElem (by simp [first, upTo, h]) fun i a _ => by
    have c : i < n := by simpa [upTo] using a
    simpa [first, upTo] using e ⟨i, by omega⟩ c
theorem first_map (g : α → β) (x : Fin m → α) : (first n x).map g = first n fun k => g (x k) := by
  simp [first, List.map_take, List.map_ofFn, Function.comp_def]
theorem first_congr {x y : Fin m → α} (h : ∀ k : Fin m, k.val < n → x k = y k) : first n x = first n y :=
  List.ext_getElem (by simp [first]) fun i a _ => by
    have : i < n ∧ i < m := by simpa [first] using a
    simpa [first] using h ⟨i, this.2⟩ this.1
theorem first_ext {x y : Fin m → α} (h : first n x = first n y) (k : Fin m) (c : k.val < n) : x k = y k :=
  Option.some.inj (by rw [← first_getElem? x k c, h, first_getElem? y k c])
theorem mem_first {x : Fin m → α} {a : α} : a ∈ first n x ↔ ∃ k : Fin m, k.val < n ∧ x k = a := by
  simp only [first, List.mem_iff_getElem, List.length_take, List.length_ofFn, List.getElem_take, List.getElem_ofFn]
  exact ⟨fun ⟨i, h, e⟩ => ⟨⟨i, by omega⟩, by simp; omega, e⟩, fun ⟨k, h, e⟩ => ⟨k, by have := k.2; omega, e⟩⟩
variable [Zero α]
theorem below_of_lt (x : Fin m → α) {k : Fin m} (h : k.val < n) : below n x k = x k := if_pos h
theorem below_of_le (x : Fin m → α) {k : Fin m} (h : n ≤ k.val) : below n x k = 0 := if_neg (by omega)
@[simp] theorem below_below (x : Fin m → α) : below n (below n x) = below n x := funext fun k => by unfold below; split <;> rfl
@[simp] theorem first_below (x : Fin m → α) : first n (below n x) = first n x := first_congr fun _ h => if_pos h
theorem eq_of_first {x y : Fin m → α} (hx : x = below n x) (hy : y = below n y) (h : ∀ k : Fin m, k.val < n → x k = y k) : x = y := by
  rw [hx, hy]; funext k; unfold below; split
  · exact h k ‹_›
  · rfl
end Refine.Ogive.Play
