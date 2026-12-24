import Rust.Gen.Kem
import Rust.Proof.Attr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! Lemmas on Verus's sequences and integers, and tactics that use them. -/

set_option linter.unusedVariables false

namespace FrodoAsm.Verus

abbrev u16 := BitVec 16
abbrev u32 := BitVec 32
abbrev u128 := BitVec 128

variable [U : Unspecified] {α : Type}

@[grind =, vseq] theorem div_ne {x y : Int} (h : y ≠ 0) : div x y = x / y := by simp [div, h]
@[grind =, vseq] theorem mod_ne {x y : Int} (h : y ≠ 0) : mod x y = x % y := by simp [mod, h]
@[vseq] theorem asNat_of_nonneg {x : Int} (h : 0 ≤ x) : asNat x = x.toNat := by simp [asNat, h]
@[simp, vseq] theorem asNat_natCast (n : Nat) : asNat (n : Int) = n := by simp [asNat]
theorem asNat_cast (x : Int) : 0 ≤ x → (asNat x : Int) = x := fun h => by simp [asNat, h]
grind_pattern asNat_cast => asNat x
theorem asU_toNat (w : Nat) (x : Int) : 0 ≤ x → x < 2 ^ w → ((asU w x).toNat : Int) = x := fun h0 h1 => by
  rw [asU, if_pos ⟨h0, h1⟩, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> [omega; skip]
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
  omega
theorem asU8_toNat (x : Int) : 0 ≤ x → x < 256 → ((asU 8 x).toNat : Int) = x := asU_toNat 8 x
theorem asU32_toNat (x : Int) : 0 ≤ x → x < 4294967296 → ((asU 32 x).toNat : Int) = x := asU_toNat 32 x
theorem asU64_toNat (x : Int) : 0 ≤ x → x < 18446744073709551616 → ((asU 64 x).toNat : Int) = x :=
  asU_toNat 64 x
grind_pattern asU8_toNat => asU 8 x
grind_pattern asU32_toNat => asU 32 x
grind_pattern asU64_toNat => asU 64 x
/-- A cast between words. -/
theorem asU_toNat_eq {v : Nat} (w : Nat) (x : BitVec v) (h : x.toNat < 2 ^ w) :
    asU w (x.toNat : Int) = x.setWidth w := by
  rw [asU, if_pos ⟨by omega, by exact_mod_cast h⟩]; simp [BitVec.ofNat_toNat]
@[vseq] theorem asU64_u8 (x : u8) : asU 64 (x.toNat : Int) = x.setWidth 64 := asU_toNat_eq _ _ (by omega)
@[vseq] theorem asU32_u8 (x : u8) : asU 32 (x.toNat : Int) = x.setWidth 32 := asU_toNat_eq _ _ (by omega)
@[vseq] theorem asU64_u32 (x : u32) : asU 64 (x.toNat : Int) = x.setWidth 64 := asU_toNat_eq _ _ (by omega)

namespace Seq
omit U in @[grind =, vseq] theorem len_new (n : Nat) (f : Int → α) : len (new n f) = n := by simp [len, new]
omit U in @[grind =, vseq] theorem len_add (s t : Seq α) : len (add s t) = len s + len t := by simp [len, add]
omit U in @[grind =, vseq] theorem len_push (s : Seq α) (a : α) : len (push s a) = len s + 1 := by simp [len, push]
omit U in @[grind =, vseq] theorem len_empty : len (empty : Seq α) = 0 := rfl
omit U in @[grind =, vseq] theorem len_nil : len ([] : Seq α) = 0 := rfl
omit U in @[grind =, vseq] theorem len_cons (a : α) (s : Seq α) : len (a :: s) = len s + 1 := rfl
omit U in @[grind =, vseq] theorem len_update (s : Seq α) (i : Int) (a : α) : len (update s i a) = len s := by
  unfold update; split <;> simp [len]
theorem len_subrange (s : Seq α) (i j : Int) : 0 ≤ i → i ≤ j → j ≤ len s → (len (subrange s i j) : Int) = j - i :=
  fun h0 h1 h2 => by
    simp only [len] at *
    rw [subrange, if_pos ⟨h0, h1, h2⟩, List.length_drop, List.length_take]; omega
grind_pattern len_subrange => subrange s i j
attribute [grind =, vseq] take skip
attribute [grind =, vseq] Kem.Seq.last Kem.drop_last

variable [Inhabited α]
theorem index_lt (s : Seq α) {i : Int} (h0 : 0 ≤ i) (h : i.toNat < s.length) : index s i = s[i.toNat] := by
  simp [index, h0, h]
@[grind =, vseq] theorem index_new (n : Nat) (f : Int → α) {i : Int} (h0 : 0 ≤ i) (h : i < n) :
    index (new n f) i = f i := by
  rw [index_lt _ h0 (by simp [new]; omega)]; simp [new, Int.toNat_of_nonneg h0]
@[grind =] theorem index_add1 (s t : Seq α) {i : Int} (h0 : 0 ≤ i) (h : i < len s) :
    index (add s t) i = index s i := by
  simp only [len] at h
  rw [index_lt _ h0 (by simp [add]; omega), index_lt _ h0 (by omega)]
  simp only [add]; rw [List.getElem_append_left]
@[grind =] theorem index_add2 (s t : Seq α) {i : Int} (h0 : len s ≤ i) (h : i < len s + len t) :
    index (add s t) i = index t (i - len s) := by
  simp only [len] at *
  rw [index_lt _ (by omega) (by simp [add]; omega), index_lt _ (by omega) (by omega)]
  simp only [add]; rw [List.getElem_append_right (by omega)]; congr 1; omega
@[grind =] theorem index_subrange (s : Seq α) {j k i : Int} (h0 : 0 ≤ j) (h1 : j ≤ k) (h2 : k ≤ len s)
    (h3 : 0 ≤ i) (h4 : i < k - j) : index (subrange s j k) i = index s (i + j) := by
  simp only [len] at *
  rw [subrange, if_pos ⟨h0, h1, h2⟩, index_lt _ h3 (by simp; omega), index_lt _ (by omega) (by omega)]
  simp only [List.getElem_drop, List.getElem_take]; congr 1; omega
@[grind =] theorem index_update_same (s : Seq α) {i : Int} (a : α) (h0 : 0 ≤ i) (h : i < len s) :
    index (update s i a) i = a := by
  simp only [len] at h
  rw [update, if_pos h0, index_lt _ h0 (by simp; omega)]; simp
@[grind =] theorem index_update_ne (s : Seq α) {i j : Int} (a : α) (h : i ≠ j) :
    index (update s j a) i = index s i := by
  rw [update]
  split
  · by_cases h0 : 0 ≤ i
    · simp [index, h0, List.getElem?_set_ne (show j.toNat ≠ i.toNat by omega)]
    · simp [index, h0]
  · rfl
@[grind =] theorem index_push_same (s : Seq α) (a : α) {i : Int} (h : i = len s) : index (push s a) i = a := by
  subst h; rw [index_lt _ (by omega) (by simp [push, len])]; simp [push, len]
@[grind =] theorem index_push_lt (s : Seq α) (a : α) {i : Int} (h0 : 0 ≤ i) (h : i < len s) :
    index (push s a) i = index s i := index_add1 s [a] h0 h
@[grind =, vseq] theorem index_cons_zero (a : α) (s : Seq α) : index (a :: s) 0 = a := by simp [index]
@[grind =] theorem index_cons_pos (a : α) (s : Seq α) {i : Int} (h0 : 0 < i) (h : i ≤ len s) :
    index (a :: s) i = index s (i - 1) := by
  simp only [len] at h
  rw [index_lt _ (by omega) (by simp; omega), index_lt _ (by omega) (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k : Nat, i = k + 1 := ⟨(i - 1).toNat, by omega⟩
  simp
theorem ext {s t : Seq α} (hl : len s = len t) (h : ∀ i : Int, 0 ≤ i → i < len s → index s i = index t i) :
    s = t := by
  refine List.ext_getElem hl fun i hs ht => ?_
  have := h i (by omega) (by simp only [len]; omega)
  rwa [index_lt s (i := i) (by omega) hs, index_lt t (i := i) (by omega) ht] at this
end Seq

theorem sum_zero (f : Int → Int) : sum 0 f = 0 := by rw [sum]; simp
theorem sum_pos (n : Nat) (f : Int → Int) : 0 < n → sum n f = sum (asNat ((n : Int) - 1)) f + f (n - 1) :=
  fun h => by rw [sum, if_neg (by omega)]
theorem sum_succ (n : Nat) (f : Int → Int) : sum (n + 1) f = sum n f + f n := by
  rw [sum_pos _ _ (by omega)]; simp

set_option hygiene false in
macro "vdec" : tactic => `(tactic| first
  | exact asNat_lt (by omega) (by omega)
  | exact Seq.len_subrange_lt _ (by omega) (by simp only [Seq.len] at *; omega)
  | omega | grind | grind [vd])

end FrodoAsm.Verus
