import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
/-! # Reversed bits and the stages of the transform -/
namespace Refine.GlazeJoined
open Finset

/-- The k low bits of i in reverse order. -/
def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => 2 ^ k * (i % 2) + rev k (i / 2)
theorem rev_lt (k i : ℕ) : rev k i < 2 ^ k := by
  induction k generalizing i with
  | zero => simp [rev]
  | succ k ih => have := ih (i / 2); rw [rev, pow_succ]; rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> omega
theorem rev_zero (k : ℕ) : rev k 0 = 0 := by induction k <;> simp [rev, *]
theorem rev_high (k b r : ℕ) (hb : b < 2) (hr : r < 2 ^ k) : rev (k + 1) (2 ^ k * b + r) = 2 * rev k r + b := by
  induction k generalizing r with
  | zero => simp only [rev] at *; omega
  | succ k ih =>
    have e1 : (2 ^ (k + 1) * b + r) % 2 = r % 2 := by rw [pow_succ, mul_right_comm]; omega
    have e2 : (2 ^ (k + 1) * b + r) / 2 = 2 ^ k * b + r / 2 := by rw [pow_succ, mul_right_comm]; omega
    rw [rev, e1, e2, ih _ (by rw [pow_succ] at hr; omega), rev.eq_2 r k]; ring
theorem rev_rev (k i : ℕ) (h : i < 2 ^ k) : rev k (rev k i) = i := by
  induction k generalizing i with
  | zero => simp only [rev] at *; omega
  | succ k ih =>
    rw [rev.eq_2 i k, rev_high _ _ _ (Nat.mod_lt _ two_pos) (rev_lt _ _), ih _ (by rw [pow_succ] at h; omega)]; omega
/-- One more, counted from the top bit down. -/
def bumped : ℕ → ℕ → ℕ
  | 0, j => j
  | k + 1, j => if 2 ^ k ≤ j then bumped k (j - 2 ^ k) else j + 2 ^ k
theorem bumped_rev (k i : ℕ) (h : i + 1 < 2 ^ k) : bumped k (rev k i) = rev k (i + 1) := by
  induction k generalizing i with
  | zero => simp at h
  | succ k ih =>
    have := rev_lt k (i / 2)
    rw [pow_succ] at h
    rw [bumped, rev, rev]
    rcases Nat.mod_two_eq_zero_or_one i with q | q
    · rw [q, show (i + 1) % 2 = 1 by omega, show (i + 1) / 2 = i / 2 by omega, if_neg (by omega)]; omega
    · rw [q, show (i + 1) % 2 = 0 by omega, show (i + 1) / 2 = i / 2 + 1 by omega, if_pos (by omega), ← ih _ (by omega)]
      simp
theorem and_top {m j : ℕ} (h : j < 2 ^ (m + 1)) : j &&& 2 ^ m ≠ 0 ↔ 2 ^ m ≤ j := by
  have p : 0 < 2 ^ m := by positivity
  have t : j.testBit m = decide (2 ^ m ≤ j) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : j / 2 ^ m < 2 := by rw [Nat.div_lt_iff_lt_mul p]; rwa [pow_succ'] at h
    by_cases c : 2 ^ m ≤ j
    · have : 1 ≤ j / 2 ^ m := (Nat.one_le_div_iff p).2 c
      rw [show j / 2 ^ m = 1 by omega]; simp [c]
    · rw [Nat.div_eq_of_lt (by omega)]; simp [c]
  constructor
  · intro c
    by_contra q
    refine c (Nat.eq_of_testBit_eq fun i => ?_)
    by_cases e : m = i
    · subst e; simp [t, q]
    · simp [Nat.testBit_two_pow_of_ne e]
  · intro c z
    have := congrArg (·.testBit m) z
    simp [t, c] at this
theorem or_top {m j : ℕ} (h : j < 2 ^ m) : j ||| 2 ^ m = j + 2 ^ m := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [mul_one] at this
  rw [Nat.or_comm, ← this, add_comm]
theorem xor_top {m j : ℕ} (h : j < 2 ^ (m + 1)) (c : 2 ^ m ≤ j) : j ^^^ 2 ^ m = j - 2 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' c
  have hr : r < 2 ^ m := by rw [pow_succ] at h; omega
  rw [Nat.add_sub_cancel, ← or_top hr]
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases q : m = i
  · subst q; simp [Nat.testBit_lt_two_pow hr]
  · simp [Nat.testBit_two_pow_of_ne q]

variable {K : Type} [Field K]
theorem sum_pairs (f : ℕ → K) (n : ℕ) : ∑ v ∈ range (2 * n), f v = ∑ u ∈ range n, (f (2 * u) + f (2 * u + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]
/-- The values after the stage of blocks of 2^s, where 2^m blocks remain. -/
def stage (A : ℕ → K) (w : K) (m s p : ℕ) : K :=
  ∑ u ∈ range (2 ^ s), A (2 ^ m * u + rev m (p / 2 ^ s)) * (w ^ 2 ^ m) ^ (u * (p % 2 ^ s))
theorem stage_first (A : ℕ → K) (w : K) (k p : ℕ) : stage A w k 0 p = A (rev k p) := by simp [stage]
theorem stage_last (A : ℕ → K) (w : K) (k p : ℕ) (h : p < 2 ^ k) : stage A w 0 k p = ∑ u ∈ range (2 ^ k), A u * (w ^ p) ^ u := by
  simp only [stage, rev, pow_zero, one_mul, add_zero, pow_one, Nat.mod_eq_of_lt h]
  exact sum_congr rfl fun u _ => by rw [← pow_mul, mul_comm p]
/-- One stage of butterflies. -/
theorem stage_step (A : ℕ → K) (w : K) (m s b t : ℕ) (ht : t < 2 ^ s) (hw : w ^ 2 ^ (m + s) = -1) :
    let g := stage A w (m + 1) s; let p := 2 * 2 ^ s * b + t
    stage A w m (s + 1) p = g p + g (p + 2 ^ s) * (w ^ 2 ^ m) ^ t ∧
    stage A w m (s + 1) (p + 2 ^ s) = g p - g (p + 2 ^ s) * (w ^ 2 ^ m) ^ t := by
  intro g p
  have q : 0 < 2 ^ s := by positivity
  have split (x y : ℕ) (hy : y < 2 ^ s) : (2 ^ s * x + y) / 2 ^ s = x ∧ (2 ^ s * x + y) % 2 ^ s = y :=
    ⟨by rw [Nat.mul_add_div q, Nat.div_eq_of_lt hy, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩
  have wide (y : ℕ) (hy : y < 2 * 2 ^ s) : (2 * 2 ^ s * b + y) / 2 ^ (s + 1) = b ∧ (2 * 2 ^ s * b + y) % 2 ^ (s + 1) = y := by
    rw [pow_succ']
    exact ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩
  have e0 := split (2 * b) t ht
  have e1 := split (2 * b + 1) t ht
  rw [show 2 ^ s * (2 * b) + t = p by simp only [p]; ring] at e0
  rw [show 2 ^ s * (2 * b + 1) + t = p + 2 ^ s by simp only [p]; ring] at e1
  have f0 := wide t (by omega)
  have f1 := wide (t + 2 ^ s) (by omega)
  rw [← add_assoc] at f1
  have r0 : rev (m + 1) (2 * b) = rev m b := by rw [rev]; simp
  have r1 : rev (m + 1) (2 * b + 1) = 2 ^ m + rev m b := by rw [rev, show (2 * b + 1) / 2 = b by omega]; simp
  have neg : (w ^ 2 ^ m) ^ 2 ^ s = -1 := by rw [← pow_mul, ← pow_add, hw]
  have sq : w ^ 2 ^ (m + 1) = (w ^ 2 ^ m) ^ 2 := by rw [← pow_mul, pow_succ]
  simp only [g, stage, e0.1, e0.2, e1.1, e1.2, r0, r1, sq]
  rw [show p = 2 * 2 ^ s * b + t from rfl, f0.1, f0.2, f1.1, f1.2, pow_succ' 2 s, sum_pairs, sum_pairs, sum_mul, ← sum_add_distrib,
    ← sum_sub_distrib]
  generalize w ^ 2 ^ m = ω at *
  have a0 (u : ℕ) : 2 ^ m * (2 * u) + rev m b = 2 ^ (m + 1) * u + rev m b := by ring
  have a1 (u : ℕ) : 2 ^ m * (2 * u + 1) + rev m b = 2 ^ (m + 1) * u + (2 ^ m + rev m b) := by ring
  refine ⟨sum_congr rfl fun u _ => by rw [a0, a1]; ring, sum_congr rfl fun u _ => ?_⟩
  have b0 : ω ^ (2 * u * (t + 2 ^ s)) = (ω ^ 2) ^ (u * t) := by
    rw [show 2 * u * (t + 2 ^ s) = 2 * (u * t) + 2 ^ s * (2 * u) by ring, pow_add, pow_mul, pow_mul ω (2 ^ s), neg, pow_mul (-1 : K)]; simp
  have b1 : ω ^ ((2 * u + 1) * (t + 2 ^ s)) = -((ω ^ 2) ^ (u * t) * ω ^ t) := by
    rw [show (2 * u + 1) * (t + 2 ^ s) = 2 * u * (t + 2 ^ s) + t + 2 ^ s by ring, pow_add, pow_add, b0, neg]; ring
  rw [a0, a1, b0, b1]; ring
/-- The sum over all powers of a root. -/
theorem sum_root {w : K} {n u j : ℕ} (h : IsPrimitiveRoot w n) (hu : u < n) (hj : j < n) :
    ∑ i ∈ range n, (w ^ i) ^ u * (w⁻¹ ^ j) ^ i = if u = j then (n : K) else 0 := by
  have w0 : w ≠ 0 := h.ne_zero (by omega)
  have e (i : ℕ) : (w ^ i) ^ u * (w⁻¹ ^ j) ^ i = (w ^ u * w⁻¹ ^ j) ^ i := by rw [mul_pow, ← pow_mul, ← pow_mul w u, mul_comm i]
  simp only [e]
  split
  · rename_i q; subst q; simp [w0]
  · rename_i q
    have ne : w ^ u * w⁻¹ ^ j ≠ 1 := fun c => q (h.pow_inj hu hj (by rwa [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ w0)] at c))
    have one : (w ^ u * w⁻¹ ^ j) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm u, mul_comm j, pow_mul, pow_mul, inv_pow, h.pow_eq_one]; simp
    have := mul_geom_sum (w ^ u * w⁻¹ ^ j) n
    rw [one, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)

end Refine.GlazeJoined
