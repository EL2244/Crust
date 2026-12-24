import Refine.Pingo.Proof.Seeds.Defs
/-! # Numbers written by bits of a stream -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset
variable (st : Masks.Stream)

theorem num_succ (o n : ℕ) : Masks.number st o (n + 1) = Masks.number st o n + (st (o + n)).toNat * 2 ^ n := by
  simp [Masks.number, sum_range_succ]
theorem num_lt (o n : ℕ) : Masks.number st o n < 2 ^ n := by
  induction n with
  | zero => simp [Masks.number]
  | succ n ih => rw [num_succ, pow_succ]; cases st (o + n) <;> simp <;> omega
theorem num_add (o a b : ℕ) : Masks.number st o (a + b) = Masks.number st o a + 2 ^ a * Masks.number st (o + a) b := by
  induction b with
  | zero => simp [Masks.number]
  | succ b ih => rw [← Nat.add_assoc, num_succ, num_succ, ih, pow_add, Nat.add_assoc o]; ring
theorem num_testBit (o n b : ℕ) : (Masks.number st o n).testBit b = (decide (b < n) && st (o + b)) := by
  induction n with
  | zero => simp [Masks.number]
  | succ n ih =>
    rw [num_succ, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (num_lt st o n), ih]
    rcases Nat.lt_trichotomy b n with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h]
    · cases st (o + b) <;> simp
    · have : ¬ b < n + 1 := by omega
      simp only [this, h.not_gt, if_false, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by omega)))
theorem num_congr {st' : Masks.Stream} {o o' n : ℕ} (h : ∀ b < n, st (o + b) = st' (o' + b)) :
    Masks.number st o n = Masks.number st' o' n := sum_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]
theorem eq_num {x o n : ℕ} (h : ∀ b, x.testBit b = (decide (b < n) && st (o + b))) : x = Masks.number st o n :=
  Nat.eq_of_testBit_eq fun b => by rw [h, num_testBit]
theorem ones_le (o n : ℕ) : Masks.ones st o n ≤ n := by
  unfold Masks.ones
  exact (sum_le_sum fun i _ => Bool.toNat_le _).trans (by simp)
theorem filter_ones (o n m : ℕ) (h : n ≤ m) : ((List.range m).filter (Masks.number st o n).testBit).length = Masks.ones st o n := by
  have key : ∀ k, ((List.range k).filter (Masks.number st o n).testBit).length = Masks.ones st o (min k n) := by
    intro k
    induction k with
    | zero => simp [Masks.ones]
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_singleton, num_testBit]
      by_cases c : k < n
      · rw [min_eq_left c.le, min_eq_left c, Masks.ones, Masks.ones, sum_range_succ]
        cases st (o + k) <;> simp [c]
      · rw [min_eq_right (by omega), min_eq_right (by omega)]; simp [c]
  rw [key, min_eq_right h]

theorem read_succ (f : Flow) (i n : ℕ) : read f i (n + 1) = f i :: read f (i + 1) n := by
  simp only [Mldsa.read, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, List.cons.injEq, true_and]
  congr 1; funext j; congr 1; omega
theorem num_bytes (f : Flow) (n : ℕ) : ∀ i, Masks.number (bitsOf f) (8 * i) (8 * n) = number (read f i n) := by
  induction n with
  | zero => intro i; simp [Masks.number, Mldsa.read, number]
  | succ n ih =>
    intro i
    rw [read_succ, number_cons, ← ih, show 8 * (n + 1) = 8 + 8 * n by ring, num_add, show 8 * i + 8 = 8 * (i + 1) by ring]
    congr 1
    refine (eq_num _ fun b => ?_).symm
    by_cases c : b < 8
    · simp only [c, decide_true, Bool.true_and, bitsOf]
      rw [show (8 * i + b) / 8 = i by omega, show (8 * i + b) % 8 = b by omega]
    · simp only [c, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow ((f i).isLt.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 8 ≤ b)))
theorem number_sum (n : ℕ) (b : Fin n → Fin 256) : number (List.ofFn b) = ∑ i, (b i).val * 256 ^ i.val := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    rw [List.ofFn_succ, number_cons, ih, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1; exact sum_congr rfl fun i _ => by ring

/-- The bits that a window over two words holds. -/
theorem window {lo hi x q s n : ℕ} (hs : s < 64) (hn : n < 64) (hlo : lo < 2 ^ 64) (h0 : ∀ b < 64, lo.testBit b = st (64 * q + b))
    (h1 : 64 < s + n → ∀ b < 64, hi.testBit b = st (64 * (q + 1) + b))
    (hx : ∀ b < n, x.testBit b = if 64 ≤ s + b then hi.testBit (s + b - 64) else false) :
    (lo >>> s ||| x) &&& (2 ^ n - 1) = Masks.number st (64 * q + s) n := by
  refine eq_num _ fun b => ?_
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases c : b < n
  · simp only [c, decide_true, Bool.and_true, Bool.true_and, hx b c]
    by_cases d : 64 ≤ s + b
    · rw [if_pos d, Nat.testBit_lt_two_pow (hlo.trans_le (Nat.pow_le_pow_right (by norm_num) d)), h1 (by omega) _ (by omega),
        Bool.false_or]
      congr 1; omega
    · rw [if_neg d, h0 _ (by omega), Bool.or_false, Nat.add_assoc]
  · simp [c]
theorem shl_bit (hi k b : ℕ) (hb : b < 64) : (hi <<< k % 2 ^ 64).testBit b = if k ≤ b then hi.testBit (b - k) else false := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; split <;> simp [*]

theorem bmod_of {M : ℕ} {y v : ℤ} (h : y % M = v % M) (h1 : -((M : ℤ) / 2) ≤ v) (h2 : v < (M + 1) / 2) : y.bmod M = v := by
  rw [← Int.emod_bmod, h, Int.emod_bmod]; exact Int.bmod_eq_of_le h1 h2
theorem sw_of {x : U64} {v : ℤ} (h : (x.val : ℤ) % 2 ^ 64 = v % 2 ^ 64) (hv : |v| < 2 ^ 63) : sw x = v := by
  have e : ((2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 := Nat.cast_pow 2 64
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  exact bmod_of (by rw [e]; exact h) (by rw [e]; omega) (by rw [e]; omega)

end Sd
end Refine.Pingo
