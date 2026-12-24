import Refine.GlazeLasting.Statement.Grown
import Refine.GlazeLasting.Proof.Trees.Base
/-! # XOR on strings and words, and the reversal of bits -/
namespace Refine.GlazeLasting.Trees
open Rust
open Common (Bytes)
open GlazeJoined (zeros)

theorem xor_length (a b : Bytes) : (xor a b).length = min a.length b.length := by simp [xor]
theorem xor_append {a b c d : Bytes} (h : a.length = c.length) : xor (a ++ b) (c ++ d) = xor a c ++ xor b d := List.zipWith_append h
theorem byte_xor (x y : Fin 256) : (Fin.ofNat 256 (x.val ^^^ y.val)).val = x.val ^^^ y.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
instance : RightCommutative xor := ⟨fun a b c => by
  apply List.ext_getElem (by simp [xor_length]; omega)
  intro i h1 h2
  simp only [xor, List.getElem_zipWith, byte_xor]
  congr 1; ac_rfl⟩
theorem xor_comm' (a b : Bytes) : xor a b = xor b a := by
  apply List.ext_getElem (by simp [xor_length]; omega)
  intro i h1 h2
  simp only [xor, List.getElem_zipWith]
  rw [Nat.xor_comm]
theorem xorAll_perm {n} {l l' : List Bytes} (h : l.Perm l') : xorAll n l = xorAll n l' := h.foldl_eq _
theorem xor_zeros {a : Bytes} {n} (h : a.length = n) : xor a (zeros n) = a := by
  apply List.ext_getElem (by simp [xor_length, zeros, h])
  intro i h1 h2
  simp [xor, zeros]
theorem xorAll_length {n} {l : List Bytes} (h : ∀ x ∈ l, x.length = n) : (xorAll n l).length = n := by
  induction l using List.reverseRecOn with
  | nil => simp [xorAll, zeros]
  | append_singleton l x ih =>
    rw [xorAll, List.foldl_concat, xor_length, ← xorAll, ih fun y hy => h y (by simp [hy]), h x (by simp), min_self]
theorem xorAll_zeros (n) (l : List Bytes) : xorAll n (zeros n :: l) = xorAll n l := by
  rw [xorAll, List.foldl_cons, xor_zeros (by simp [zeros]), xorAll]
theorem le_xor (n a b : ℕ) : le n (a ^^^ b) = xor (le n a) (le n b) := by
  apply List.ext_getElem (by simp [xor_length])
  intro i h1 h2
  simp only [le, xor, List.getElem_zipWith, List.getElem_map, List.getElem_range]
  apply Fin.ext
  rw [byte_xor]
  show _ % 2 ^ 8 = _ % 2 ^ 8 ^^^ _ % 2 ^ 8
  rw [show 256 ^ i = 2 ^ (8 * i) by rw [pow_mul]; rfl, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

/-- k words of eight bytes. -/
def ws (k : ℕ) (a : ℕ → ℕ) : Bytes := (List.range k).flatMap fun w => le 8 (a w)
theorem ws_succ (k a) : ws (k + 1) a = ws k a ++ le 8 (a k) := by simp [ws, List.range_succ]
@[simp] theorem ws_length (k a) : (ws k a).length = 8 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ws_succ, List.length_append, ih, le_length]; ring
theorem ws_congr {k a b} (h : ∀ w < k, a w = b w) : ws k a = ws k b :=
  List.flatMap_congr fun w hw => by rw [h w (List.mem_range.1 hw)]
theorem ws_xor (k a b) : ws k (fun w => a w ^^^ b w) = xor (ws k a) (ws k b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ws_succ, ws_succ, ws_succ, xor_append (by simp), ih, le_xor]
theorem ws_zero (k) : ws k (fun _ => 0) = zeros (8 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ws_succ, ih, zeros, zeros, Nat.mul_succ, List.replicate_add]; rfl
theorem ws_fold (k) (W : ℕ → ℕ → ℕ) (l : List ℕ) :
    ws k (fun w => l.foldl (fun x p => x ^^^ W p w) 0) = xorAll (8 * k) (l.map fun p => ws k (W p)) := by
  induction l using List.reverseRecOn with
  | nil => exact ws_zero k
  | append_singleton l x ih => simp only [List.foldl_concat, List.map_append, List.map_singleton, xorAll, ws_xor, ih]
theorem ws_read (k) (f : ℕ → Fin 256) : ws k (fun w => number (Mldsa.read f (8 * w) 8)) = Mldsa.read f 0 (8 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ws_succ, ih, le_read, Nat.mul_succ, read_add, Nat.zero_add]
theorem ws_bytes (k) (x : Bytes) (h : 8 * k ≤ x.length) : ws k (fun w => number ((x.drop (8 * w)).take 8)) = x.take (8 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := le_number ((x.drop (8 * k)).take 8)
    rw [List.length_take, List.length_drop, min_eq_left (by omega)] at this
    rw [ws_succ, ih (by omega), this, Nat.mul_succ, List.take_add]

/-- The reversal of l bits. -/
abbrev rev (l p : ℕ) : ℕ := ix (fun _ => 0) l p
theorem rev_lt (l p) : rev l p < 2 ^ l := ix_lt (fun _ => Nat.zero_le 1) l p
theorem rev_bit {l p} (h : p < 2 ^ l) (j) : (rev l p).testBit j = (decide (j < l) && p.testBit (l - 1 - j)) := by
  induction l generalizing p j with
  | zero => simp [ix]
  | succ l ih =>
    have e : rev (l + 1) p = 2 * rev l (p % 2 ^ l) + (p.testBit l).toNat := by
      rw [pow_succ] at h
      simp only [ix]; split
      · next c => rw [Nat.mod_eq_of_lt c, Nat.testBit_lt_two_pow c]; rfl
      · next c =>
        rw [show p % 2 ^ l = p - 2 ^ l by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by rw [pow_succ]; omega)]; rfl
    rw [e]
    cases j with
    | zero => rw [Nat.testBit_zero]; cases c : p.testBit l <;> simp [c, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, show (2 * rev l (p % 2 ^ l) + (p.testBit l).toNat) / 2 = rev l (p % 2 ^ l) by cases p.testBit l <;> simp <;> omega,
        ih (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow, show l + 1 - 1 - (j + 1) = l - 1 - j by omega]
      by_cases c : j < l
      · simp [c, show l - 1 - j < l by omega]
      · simp [c]
theorem rev_rev {l p} (h : p < 2 ^ l) : rev l (rev l p) = p := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [rev_bit (rev_lt l p), rev_bit h]
  by_cases c : j < l
  · simp [c, show l - 1 - j < l by omega, show l - 1 - (l - 1 - j) = j by omega]
  · simp [c, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt c)))]
theorem double_xor (x y a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) : (2 * x + a) ^^^ (2 * y + b) = 2 * (x ^^^ y) + (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro j
  have t (x a : ℕ) (h : a < 2 ^ 1) := Nat.testBit_two_pow_mul_add x h j
  simp only [pow_one] at t
  rw [Nat.testBit_xor, t _ _ (by omega), t _ _ (by omega), t _ _ (Nat.xor_lt_two_pow (n := 1) (by omega) (by omega))]
  split <;> simp [Nat.testBit_xor]
theorem ix_rev {bit : ℕ → ℕ} (hb : ∀ l, bit l ≤ 1) {l p} (h : p < 2 ^ l) : ix bit l p = rev l p ^^^ ix bit l 0 := by
  induction l generalizing p with
  | zero => simp [ix]
  | succ l ih =>
    have := hb l
    rw [pow_succ] at h
    rw [ix_low (p := 0) (by positivity)]
    simp only [ix]; split
    · rw [double_xor _ _ _ _ (by omega) this, ← ih ‹_›, Nat.zero_xor]
    · rw [double_xor _ _ _ _ (by omega) this, ← ih (by omega)]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with e | e <;> simp [e]
theorem eight_xor (x y w : ℕ) (h : w < 8) : (8 * x + w) ^^^ 8 * y = 8 * (x ^^^ y) + w := by
  apply Nat.eq_of_testBit_eq; intro j
  have t (x a : ℕ) (h : a < 2 ^ 3) := Nat.testBit_two_pow_mul_add x h j
  have t0 := t y 0 (by norm_num)
  norm_num at t t0
  rw [Nat.testBit_xor, t _ _ h, t _ _ h, t0]
  split <;> simp [Nat.testBit_xor, *]
theorem block_xor (a B k : ℕ) (h : k < 2 ^ a) : (2 * 2 ^ a * B + k) ^^^ 2 ^ a = 2 * 2 ^ a * B + 2 ^ a + k := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [show 2 * 2 ^ a * B + k = 2 ^ a * (2 * B) + k by ring, show 2 * 2 ^ a * B + 2 ^ a + k = 2 ^ a * (2 * B + 1) + k by ring, Nat.testBit_xor,
    Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow]
  split
  · rw [decide_eq_false (by omega), Bool.xor_false]
  · rw [← xor_one B 0 (by omega), Nat.add_zero, Nat.testBit_xor]
    congr 1
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    exact decide_eq_decide.2 (by omega)
end Refine.GlazeLasting.Trees
