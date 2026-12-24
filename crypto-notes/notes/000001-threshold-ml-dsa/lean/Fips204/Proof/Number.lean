import Common.MLDSA
import Fips204.Statement.Algorithms
/-! # An accumulator of bits

A writer keeps the bits that it has not yet sent in an accumulator, and a reader keeps those that it has not yet used.
Wrote and Took are the invariants of the two loops. Both speak of the number whose bytes, low end first, are the string. -/
namespace Fips204.Pack
open Finset Common

/-- The number whose bytes, low end first, are x. -/
def number (x : Bytes) : ℕ := Nat.ofDigits 256 (x.map Fin.val)

/-- The number whose digits in base 2^b are the first m values of v. -/
def joined (b : ℕ) (v : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, v i * 2 ^ (b * i)
theorem joined_succ (b v m) : joined b v (m + 1) = joined b v m + v m * 2 ^ (b * m) := sum_range_succ _ _
theorem joined_add (b v m n) : joined b v (m + n) = joined b v m + 2 ^ (b * m) * joined b (fun i => v (m + i)) n := by
  simp only [joined, sum_range_add, mul_sum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [mul_add, pow_add]; ring
theorem joined_congr {b m : ℕ} {v w : ℕ → ℕ} (h : ∀ i < m, v i = w i) : joined b v m = joined b w m :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

@[simp] theorem number_nil : number [] = 0 := rfl
theorem number_cons (a : Fin 256) (x : Bytes) : number (a :: x) = a.val + 256 * number x := by
  simp [number, Nat.ofDigits_cons]
theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  simp [number, Nat.ofDigits_append]
theorem number_lt (x : Bytes) : number x < 256 ^ x.length := by
  induction x with
  | nil => simp
  | cons a x ih => rw [number_cons, List.length_cons, pow_succ]; have := a.isLt; omega
theorem number_byte (x : Bytes) (j : ℕ) (h : j < x.length) : number x / 256 ^ j % 256 = x[j].val := by
  induction x generalizing j with
  | nil => simp at h
  | cons a x ih =>
    have := a.isLt
    cases j with
    | zero => simp [number_cons]
    | succ j =>
      rw [number_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (a.val + 256 * number x) / 256 = number x by omega]
      exact ih j (by simpa using h)
/-- A string of the right length is bitPack of the values whose digits make its number. -/
theorem eq_bitPack {n b : ℕ} (v : Fin n → ℕ) (w : ℕ → ℕ) (hw : ∀ i : Fin n, w i = v i) (x : Bytes)
    (hl : x.length = n * b / 8) (hn : number x = joined b w n) : x = Common.bitPack b v := by
  have e : ∑ i, v i * 2 ^ (b * i.val) = number x := by
    rw [hn, joined, ← Fin.sum_univ_eq_sum_range (fun i => w i * 2 ^ (b * i))]
    exact sum_congr rfl fun i _ => by rw [hw]
  refine List.ext_getElem (by simp [Common.bitPack, hl]) fun j h1 h2 => Fin.ext ?_
  simp only [Common.bitPack, List.getElem_ofFn, Fin.val_ofNat, e]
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
  value : number out + 256 ^ out.length * acc = joined b v m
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
    (hy : number y = acc % 2 ^ (8 * r)) : Wrote b v m (out ++ y) (acc >>> (8 * r)) (held - 8 * r) := by
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨by have := h.count; rw [List.length_append]; omega, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hr]; exact h.small
  · rw [← h.value, number_append, List.length_append, hl, hy, pow_add, pow256 r]
    conv_rhs => rw [← Nat.mod_add_div acc (2 ^ (8 * r))]
    ring
theorem Wrote.send_byte (h : Wrote b v m out acc held) (y : Fin 256) (hr : 8 ≤ held) (hy : y.val = acc % 256) :
    Wrote b v m (out ++ [y]) (acc >>> 8) (held - 8) :=
  h.send (r := 1) [y] rfl hr (by simp [number_cons, hy])
theorem Wrote.done (h : Wrote b v m out acc 0) : number out = joined b v m := by
  have := h.small; have e := h.value
  rw [show acc = 0 by omega] at e; simpa using e

/-! ## The reader -/
/-- The reader has given m values and used the first k bytes of x, and acc holds the held bits that are left. -/
structure Took (b : ℕ) (x : Bytes) (m k acc held : ℕ) : Prop where
  count : 8 * k = b * m + held
  within : k ≤ x.length
  value : acc = number (x.take k) / 2 ^ (b * m)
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
theorem Took.low (h : Took b x m k acc held) (hb : b ≤ held) : acc % 2 ^ b = number x / 2 ^ (b * m) % 2 ^ b := by
  conv_rhs => rw [← List.take_append_drop k x, number_append, List.length_take, min_eq_left h.within, pow256, h.count,
    pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), ← h.value, ← Nat.add_sub_cancel' hb, pow_add, mul_assoc,
    Nat.add_mul_mod_self_left]
theorem Took.give (h : Took b x m k acc held) (hb : b ≤ held) : Took b x (m + 1) k (acc >>> b) (held - b) :=
  ⟨by have := h.count; rw [mul_add]; omega, h.within, by
    rw [Nat.shiftRight_eq_div_pow, h.value, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one]⟩
end Fips204.Pack
