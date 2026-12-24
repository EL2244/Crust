import Refine.GlazeSamples.Statement.Bytes
import Refine.GlazeLasting.Proof.Arith.Words
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # Fields of bits in numbers -/
noncomputable section
namespace Refine.GlazeSamples.Packed.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical
open Common (Bytes)
open MoulinUnaided.Ring (big)

theorem pow8 (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
theorem digits_lt (n : ℕ) (v : List ℕ) (h : ∀ y ∈ v, y < 2 ^ n) : Nat.ofDigits (2 ^ n) v < 2 ^ (n * v.length) := by
  induction v with
  | nil => simp
  | cons a l ih =>
    have := ih fun y m => h y (.tail _ m); have := h a (.head _)
    rw [Nat.ofDigits_cons, List.length_cons, Nat.mul_succ, pow_add]; nlinarith
theorem digits_get (n : ℕ) (v : List ℕ) (h : ∀ y ∈ v, y < 2 ^ n) (i : ℕ) (hi : i < v.length) : Nat.ofDigits (2 ^ n) v / 2 ^ (n * i) % 2 ^ n = v[i] := by
  induction v generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := h a (.head _)
    rw [Nat.ofDigits_cons]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [Nat.mul_succ, pow_add, mul_comm (2 ^ (n * i)), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]
      exact ih (fun y m => h y (.tail _ m)) i (by simpa using hi)
theorem digits_read (n N count : ℕ) : Nat.ofDigits (2 ^ n) ((List.range count).map fun i => N / 2 ^ (n * i) % 2 ^ n) = N % 2 ^ (n * count) := by
  induction count with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, List.length_map, List.length_range, Nat.mul_succ, pow_add, Nat.mod_mul, ← pow_mul]; simp
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1; exact Fin.ext (by show (a.val + 256 * number x) % 256 = a.val; omega)
theorem read_packed (n : ℕ) (v : List ℕ) (h : ∀ y ∈ v, y < 2 ^ n) : readSamples n v.length (samples n v) = some v := by
  have lt := digits_lt n v h
  have e : number (samples n v) = Nat.ofDigits (2 ^ n) v := by
    rw [samples, number_le, pow8]; exact Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [readSamples, if_pos ⟨by simp [samples], e ▸ lt⟩, e]
  exact congrArg some (List.ext_getElem (by simp) fun i h1 h2 => by simpa using digits_get n v h i h2)
theorem packed_read (n count : ℕ) (b : Bytes) (v : List ℕ) (h : readSamples n count b = some v) : samples n v = b ∧ v.length = count ∧ ∀ y ∈ v, y < 2 ^ n := by
  rw [readSamples] at h
  split at h
  · next c =>
    cases h
    refine ⟨?_, by simp, fun y m => ?_⟩
    · rw [samples, digits_read, Nat.mod_eq_of_lt c.2, List.length_map, List.length_range, ← c.1, le_number]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by positivity)
  · cases h
/-- Word w of a number below 2^n has the width of the code. -/
theorem word_lt {n x w : ℕ} (hx : x < 2 ^ n) (hw : 64 * w < n) : x / 2 ^ (64 * w) % 2 ^ 64 < 2 ^ min (n - 64 * w) 64 := by
  rcases le_total (n - 64 * w) 64 with c | c
  · rw [min_eq_left c]
    refine (Nat.mod_le _ _).trans_lt ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_)
    rw [← pow_add, Nat.sub_add_cancel hw.le]; exact hx
  · rw [min_eq_right c]; exact Nat.mod_lt _ (by positivity)
theorem word_next (x w : ℕ) : x % 2 ^ (64 * (w + 1)) = x % 2 ^ (64 * w) + 2 ^ (64 * w) * (x / 2 ^ (64 * w) % 2 ^ 64) := by
  rw [Nat.mul_succ, pow_add, Nat.mod_mul]
/-- The same word of a field of n bits at place t of N. -/
theorem word_read {n w : ℕ} (N t : ℕ) (hw : 64 * w < n) : N / 2 ^ t % 2 ^ n / 2 ^ (64 * w) % 2 ^ 64 = N / 2 ^ (t + 64 * w) % 2 ^ min (n - 64 * w) 64 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rw [show i + 64 * w + t = i + (t + 64 * w) by omega]
  by_cases c : i < min (n - 64 * w) 64
  · simp [c, show i < 64 by omega, show i + 64 * w < n by omega]
  · by_cases d : i < 64
    · simp [c, show ¬ i + 64 * w < n by omega]
    · simp [c, d]
theorem words_of (x : moulin_mpc.ring.int192.I192) (v : ℕ) (h : big x = v) (j : ℕ) (hj : j < 3) : (x.val[j]!).val = v / 2 ^ (64 * j) % 2 ^ 64 := by
  obtain ⟨a, b, c, rfl⟩ := MoulinUnaided.Ring.three x
  have := MoulinUnaided.Ring.lt64 a; have := MoulinUnaided.Ring.lt64 b; have := MoulinUnaided.Ring.lt64 c
  rw [MoulinUnaided.Ring.big_three] at h
  have e : v = a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val := by split at h <;> omega
  interval_cases j <;> simp [e] <;> omega
theorem of_words (x : moulin_mpc.ring.int192.I192) (v : ℕ) (hv : v < 2 ^ 176) (h : ∀ j < 3, (x.val[j]!).val = v / 2 ^ (64 * j) % 2 ^ 64) : big x = v := by
  obtain ⟨a, b, c, rfl⟩ := MoulinUnaided.Ring.three x
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  simp at h0 h1 h2
  rw [MoulinUnaided.Ring.big_three]; split <;> omega

end Refine.GlazeSamples.Packed.Own
