import Rime.Mldsa87.Proof.HashBytes.CodeSpec
import Rime.Mldsa87.Masked.Model.Functions
import Rust.Std.Bytes
/-! # An accumulator of bits

A writer keeps the bits that it has not yet sent in an accumulator, and a reader keeps those that it has not yet used.
Wrote and Took are the invariants of the two loops. Both speak of the number whose bytes, low end first, are the string. -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Finset Common Rime.Mldsa87.Encoding Rust

/-- The number whose digits in base 2^b are the first m values of v. -/
def joined (b : ℕ) (v : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, v i * 2 ^ (b * i)
theorem joined_succ (b v m) : joined b v (m + 1) = joined b v m + v m * 2 ^ (b * m) := sum_range_succ _ _
theorem joined_add (b v m n) : joined b v (m + n) = joined b v m + 2 ^ (b * m) * joined b (fun i => v (m + i)) n := by
  simp only [joined, sum_range_add, mul_sum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [mul_add, pow_add]; ring
theorem joined_congr {b m : ℕ} {v w : ℕ → ℕ} (h : ∀ i < m, v i = w i) : joined b v m = joined b w m :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

@[simp] theorem number_nil : Rust.number [] = 0 := rfl
theorem number_append (x y : Bytes) : Rust.number (x ++ y) = Rust.number x + 256 ^ x.length * Rust.number y := by
  simp [Rust.number, Nat.ofDigits_append]
theorem number_byte (x : Bytes) (j : ℕ) (h : j < x.length) : Rust.number x / 256 ^ j % 256 = x[j].val := by
  induction x generalizing j with
  | nil => simp at h
  | cons a x ih =>
    have := a.isLt
    cases j with
    | zero => simp [number_cons]
    | succ j =>
      rw [number_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (a.val + 256 * Rust.number x) / 256 = Rust.number x by omega]
      exact ih j (by simpa using h)
/-- A string of the right length is bitPack of the values whose digits make its number. -/
theorem eq_bitPack {n b : ℕ} (v : Fin n → ℕ) (w : ℕ → ℕ) (hw : ∀ i : Fin n, w i = v i) (x : Bytes)
    (hl : x.length = n * b / 8) (hn : Rust.number x = joined b w n) : x = bitPack b v := by
  have e : ∑ i, v i * 2 ^ (b * i.val) = Rust.number x := by
    rw [hn, joined, ← Fin.sum_univ_eq_sum_range (fun i => w i * 2 ^ (b * i))]
    exact sum_congr rfl fun i _ => by rw [hw]
  refine List.ext_getElem (by simp [bitPack, hl]) fun j h1 h2 => Fin.ext ?_
  simp only [bitPack, List.getElem_ofFn, Fin.val_ofNat, e]
  exact (number_byte x j h1).symm
theorem pow256 (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
/-- Bits above an accumulator's width go in by or as by a sum. -/
theorem or_shift {acc held : ℕ} (h : acc < 2 ^ held) (y : ℕ) : acc ||| y <<< held = acc + y * 2 ^ held := by
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]; ring
theorem shift_lt {y b held : ℕ} (h : y < 2 ^ b) : y <<< held < 2 ^ (held + b) := by
  rw [Nat.shiftLeft_eq, pow_add, mul_comm]; exact Nat.mul_lt_mul_of_pos_left h (by positivity)

/-! ## The writer -/
/-- The writer has taken m values and sent the bytes out, and acc holds the held bits that are left. -/
structure Wrote (b : ℕ) (v : ℕ → ℕ) (m : ℕ) (out : Bytes) (acc held : ℕ) : Prop where
  count : 8 * out.length + held = b * m
  small : acc < 2 ^ held
  value : Rust.number out + 256 ^ out.length * acc = joined b v m
variable {b m acc held : ℕ} {v : ℕ → ℕ} {out : Bytes}
theorem Wrote.start : Wrote b v 0 [] 0 0 := ⟨by simp, by simp, by simp [joined]⟩
theorem Wrote.take (h : Wrote b v m out acc held) (hv : v m < 2 ^ b) :
    Wrote b v (m + 1) out (acc ||| v m <<< held) (held + b) := by
  rw [or_shift h.small]
  refine ⟨by have := h.count; rw [mul_add]; omega, ?_, ?_⟩
  · have := h.small
    calc acc + v m * 2 ^ held < (v m + 1) * 2 ^ held := by rw [add_mul]; omega
      _ ≤ 2 ^ b * 2 ^ held := Nat.mul_le_mul_right _ hv
      _ = 2 ^ (held + b) := by rw [pow_add, mul_comm]
  · rw [joined_succ, ← h.value, ← h.count, pow_add, pow256]; ring
/-- It sends r bytes y, whose number is the low end of acc. -/
theorem Wrote.send (h : Wrote b v m out acc held) {r : ℕ} (y : Bytes) (hl : y.length = r) (hr : 8 * r ≤ held)
    (hy : Rust.number y = acc % 2 ^ (8 * r)) : Wrote b v m (out ++ y) (acc >>> (8 * r)) (held - 8 * r) := by
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨by have := h.count; rw [List.length_append]; omega, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hr]; exact h.small
  · rw [← h.value, number_append, List.length_append, hl, hy, pow_add, pow256 r]
    conv_rhs => rw [← Nat.mod_add_div acc (2 ^ (8 * r))]
    ring
theorem Wrote.send_byte (h : Wrote b v m out acc held) (y : Fin 256) (hr : 8 ≤ held) (hy : y.val = acc % 256) :
    Wrote b v m (out ++ [y]) (acc >>> 8) (held - 8) :=
  h.send (r := 1) [y] rfl hr (by simp [number_cons, hy])
theorem Wrote.done (h : Wrote b v m out acc 0) : Rust.number out = joined b v m := by
  have := h.small; have e := h.value
  rw [show acc = 0 by omega] at e; simpa using e

/-! ## The reader -/
/-- The reader has given m values and used the first k bytes of x, and acc holds the held bits that are left. -/
structure Took (b : ℕ) (x : Bytes) (m k acc held : ℕ) : Prop where
  count : 8 * k = b * m + held
  within : k ≤ x.length
  value : acc = Rust.number (x.take k) / 2 ^ (b * m)
variable {x : Bytes} {k : ℕ}
theorem Took.start : Took b x 0 0 0 0 := ⟨by simp, by simp, by simp⟩
theorem Took.small (h : Took b x m k acc held) : acc < 2 ^ held := by
  have := number_lt (x.take k)
  rw [List.length_take, min_eq_left h.within, pow256, h.count, pow_add] at this
  rw [h.value, Nat.div_lt_iff_lt_mul (by positivity), mul_comm]; exact this
theorem Took.fill (h : Took b x m k acc held) (hk : k < x.length) :
    Took b x m (k + 1) (acc ||| x[k].val <<< held) (held + 8) := by
  rw [or_shift h.small]
  refine ⟨by have := h.count; omega, hk, ?_⟩
  rw [List.take_succ_eq_append_getElem hk, number_append, List.length_take, min_eq_left h.within, number_cons, pow256,
    h.count, pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), ← h.value]
  simp [mul_comm]
/-- With b bits held, the low b bits are value number m. -/
theorem Took.low (h : Took b x m k acc held) (hb : b ≤ held) : acc % 2 ^ b = Rust.number x / 2 ^ (b * m) % 2 ^ b := by
  conv_rhs => rw [← List.take_append_drop k x, number_append, List.length_take, min_eq_left h.within, pow256, h.count,
    pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), ← h.value, ← Nat.add_sub_cancel' hb, pow_add, mul_assoc,
    Nat.add_mul_mod_self_left]
theorem Took.give (h : Took b x m k acc held) (hb : b ≤ held) : Took b x (m + 1) k (acc >>> b) (held - b) :=
  ⟨by have := h.count; rw [mul_add]; omega, h.within, by
    rw [Nat.shiftRight_eq_div_pow, h.value, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one]⟩

/-! ## Values read from packed bytes -/
/-- The bytes of b, then zeros. -/
def streamOf (b : Bytes) : Stream := fun i => b.getD i 0
theorem field_lt (o : Stream) (a b i : ℕ) : o.field a b i < 2 ^ b := Nat.mod_lt _ (by positivity)
theorem field_bit (o : Stream) (a i j : ℕ) {b : ℕ} (hb : b ≤ 25) (hj : j < b) :
    (o.field a b i).testBit j = (o (a + (b * i + j) / 8)).val.testBit ((b * i + j) % 8) := by
  unfold Stream.field
  generalize b * i = c
  dsimp only
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hj, Bool.true_and,
    show ∀ x y z w : ℕ, x + 256 * y + 256 ^ 2 * z + 256 ^ 3 * w = 2 ^ 8 * (2 ^ 8 * (2 ^ 8 * w + z) + y) + x by intros; ring,
    Nat.testBit_two_pow_mul_add _ (o _).isLt, Nat.testBit_two_pow_mul_add _ (o _).isLt,
    Nat.testBit_two_pow_mul_add _ (o _).isLt]
  split_ifs <;> congr 3 <;> omega
theorem high_bit {x b j : ℕ} (h : x < 2 ^ b) (hj : ¬ j < b) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem place_lt {b n i j : ℕ} (hi : i < 8 * n) (hj : j < b) : (b * i + j) / 8 < b * n := by
  have : b * (i + 1) ≤ b * (8 * n) := Nat.mul_le_mul_left _ hi
  have e : b * (8 * n) = 8 * (b * n) := by ring
  rw [mul_add] at this; omega
/-- A value reads only the bytes that hold its bits. -/
theorem field_congr {o o' : Stream} {a a' b n i : ℕ} (hb : b ≤ 25) (hi : i < 8 * n) (h : ∀ p < b * n, o (a + p) = o' (a' + p)) :
    o.field a b i = o'.field a' b i := Nat.eq_of_testBit_eq fun j => by
  by_cases hj : j < b
  · rw [field_bit _ _ _ _ hb hj, field_bit _ _ _ _ hb hj, h _ (place_lt hi hj)]
  · rw [high_bit (field_lt ..) hj, high_bit (field_lt ..) hj]
/-- On the bytes of a number, a value is a digit of the number. -/
theorem field_digit {o : Stream} {b n i S : ℕ} (hb : b ≤ 25) (hi : i < 8 * n)
    (h : ∀ p < b * n, (o p).val = S / 256 ^ p % 256) : o.field 0 b i = S / 2 ^ (b * i) % 2 ^ b := Nat.eq_of_testBit_eq fun j => by
  by_cases hj : j < b
  · rw [field_bit _ _ _ _ hb hj, zero_add, h _ (place_lt hi hj), pow256, show 256 = 2 ^ 8 from rfl]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    rw [decide_eq_true hj, decide_eq_true (Nat.mod_lt _ (by norm_num))]
    congr 2; omega
  · rw [high_bit (field_lt ..) hj, high_bit (Nat.mod_lt _ (by positivity)) hj]
theorem joined_lt {b m : ℕ} {w : ℕ → ℕ} (h : ∀ i < m, w i < 2 ^ b) : joined b w m < 2 ^ (b * m) := by
  induction m with
  | zero => simp [joined]
  | succ m ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : (w m + 1) * 2 ^ (b * m) ≤ 2 ^ b * 2 ^ (b * m) := Nat.mul_le_mul_right _ (h m (by omega))
    rw [joined_succ, mul_add, mul_one, pow_add, mul_comm (2 ^ (b * m))]
    rw [add_mul] at h2; omega
theorem joined_digit {b m i : ℕ} {w : ℕ → ℕ} (h : ∀ i < m, w i < 2 ^ b) (hi : i < m) :
    joined b w m / 2 ^ (b * i) % 2 ^ b = w i := by
  obtain ⟨k, rfl⟩ : ∃ k, m = i + (1 + k) := ⟨m - i - 1, by omega⟩
  rw [joined_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (joined_lt fun j hj => h j (by omega)),
    zero_add, joined_add, mul_one, Nat.add_mul_mod_self_left]
  simpa [joined] using Nat.mod_eq_of_lt (h i hi)
theorem joined_digits (b N m : ℕ) : joined b (fun i => N / 2 ^ (b * i) % 2 ^ b) m = N % 2 ^ (b * m) := by
  induction m with
  | zero => simp [joined, Nat.mod_one]
  | succ m ih => rw [joined_succ, ih, mul_add, mul_one, pow_add, Nat.mod_mul, mul_comm (2 ^ (b * m))]
theorem bitPack_length {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := by simp [bitPack]
/-- Reading undoes packing. -/
theorem field_bitPack {n b : ℕ} (hb : b ≤ 25) (v : Fin (8 * n) → ℕ) (hv : ∀ i, v i < 2 ^ b) (i : Fin (8 * n)) :
    (streamOf (bitPack b v)).field 0 b i = v i := by
  let w : ℕ → ℕ := fun j => if h : j < 8 * n then v ⟨j, h⟩ else 0
  have e : ∑ i, v i * 2 ^ (b * i.val) = joined b w (8 * n) := by
    rw [joined, ← Fin.sum_univ_eq_sum_range (fun i => w i * 2 ^ (b * i))]
    exact sum_congr rfl fun i _ => by simp [w]
  have hl : 8 * n * b / 8 = b * n := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), mul_comm]
  rw [field_digit (S := joined b w (8 * n)) hb i.isLt fun p hp => ?_,
    joined_digit (fun j hj => by simpa [w, hj] using hv _) i.isLt]
  · simp [w]
  · rw [streamOf, List.getD_eq_getElem _ _ (by rw [bitPack_length]; omega)]
    simp only [bitPack, List.getElem_ofFn, Fin.val_ofNat, e]
theorem field_number {n b i : ℕ} (hb : b ≤ 25) (y : Bytes) (hy : y.length = b * n) (hi : i < 8 * n) :
    (streamOf y).field 0 b i = Rust.number y / 2 ^ (b * i) % 2 ^ b :=
  field_digit hb hi fun p hp => by
    rw [streamOf, List.getD_eq_getElem _ _ (by omega), number_byte]
/-- Packing undoes reading. -/
theorem bitPack_field {n b : ℕ} (hb : b ≤ 25) (y : Bytes) (hy : y.length = b * n) :
    bitPack b (fun i : Fin (8 * n) => (streamOf y).field 0 b i) = y := by
  refine (eq_bitPack _ (fun i => Rust.number y / 2 ^ (b * i) % 2 ^ b) (fun i => (field_number hb y hy i.isLt).symm) y ?_ ?_).symm
  · rw [hy, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num), mul_comm]
  · have := number_lt y
    rw [hy, pow256, show 8 * (b * n) = b * (8 * n) by ring] at this
    rw [joined_digits, Nat.mod_eq_of_lt this]
end Rime.Mldsa87.MaskedForm.Tie
