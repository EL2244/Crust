import Refine.Flat.Proof.Math.Fixed
import Refine.Aggregate.Proof.Field.MathEq
import Aggregate.Inner.Proof.RingCheckBase.Link
/-! # The weights of the links in closed form, and the recursions of three sums -/
noncomputable section
namespace Refine.Flat.Forms
open Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Fields Refine.Aggregate.Math.Field

variable {E : Type} [Field E]

theorem sum_double (n : ℕ) (p f : ℕ → E) : ∑ j ∈ range (2 ^ (n + 1)), eqv (n + 1) p j * f j =
    (1 + p n) * ∑ j ∈ range (2 ^ n), eqv n p j * f j + p n * ∑ j ∈ range (2 ^ n), eqv n p j * f (2 ^ n + j) := by
  rw [pow_succ', two_mul, sum_range_add, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun j hj => ?_
  · rw [eqv_low p (mem_range.1 hj)]; ring
  · rw [eqv_high p (mem_range.1 hj)]; ring

variable [CharP E 2]
theorem sum_all (p : ℕ → E) : ∀ n, ∑ j ∈ range (2 ^ n), eqv n p j = 1
  | 0 => by simp [eqv]
  | n + 1 => by
    have := sum_double n p fun _ => 1
    simp only [mul_one, sum_all p n] at this
    rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The sum of the weights below s, on one more coordinate. -/
theorem below_step (p : ℕ → E) (s k : ℕ) : ∑ j ∈ range (s % 2 ^ (k + 1)), eqv (k + 1) p j =
    if s.testBit k then 1 + p k + p k * ∑ j ∈ range (s % 2 ^ k), eqv k p j
    else ∑ j ∈ range (s % 2 ^ k), eqv k p j + p k * ∑ j ∈ range (s % 2 ^ k), eqv k p j := by
  have lt : s % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ k) with e | e <;> rw [e]
  · rw [if_neg (by simp), mul_zero, add_zero, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [eqv_low p ((mem_range.1 hj).trans lt)]; ring
  · rw [if_pos (by simp), mul_one, add_comm (s % _), sum_range_add, mul_sum]
    congr 1
    · rw [sum_congr rfl fun j hj => eqv_low p (mem_range.1 hj), ← sum_mul, sum_all, one_mul]
    · exact sum_congr rfl fun j hj => by rw [eqv_high p ((mem_range.1 hj).trans lt), mul_comm]

/-- The table s turned by the first k coordinates of p. -/
def turns (p s : ℕ → E) (k d : ℕ) : E := ∑ b ∈ range (2 ^ k), eqv k p b * s ((b + d) % 64)
omit [CharP E 2] in
theorem turns_step (p s : ℕ → E) (k d : ℕ) :
    turns p s (k + 1) d = turns p s k d + p k * (turns p s k d + turns p s k ((d + 2 ^ k) % 64)) := by
  rw [turns, sum_double, turns, turns, sum_congr rfl fun b _ =>
    show eqv k p b * s ((2 ^ k + b + d) % 64) = eqv k p b * s ((b + (d + 2 ^ k) % 64) % 64) by congr 2; omega]
  ring

omit [CharP E 2] in
theorem sum_blocks (f : ℕ → E) (m : ℕ) : ∀ n, ∑ i ∈ range (m * n), f i = ∑ u ∈ range n, ∑ j ∈ range m, f (m * u + j)
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum_blocks f m n, sum_range_succ]

theorem sum_pair (n : ℕ) (a b : ℕ → E) : eqPt n a b = ∑ j ∈ range (2 ^ n), eqv n a j * eqv n b j :=
  (FrontProof.sum_eqv_eqv a b n).symm
omit [CharP E 2] in
theorem block_bits (p : ℕ → E) :
    (∏ k ∈ Ico 10 13, if (7168 : ℕ).testBit k then p k else 1 + p k) = eqv 3 (drop 10 p) 7 := by
  rw [prod_Ico_eq_prod_range, eqv]
  refine prod_congr rfl fun k hk => ?_
  have : k < 3 := mem_range.1 hk
  interval_cases k <;> rfl
theorem linkWeight_planes (l : Link E) {wp bp : ℕ → E} (h : l.wt = fun b i => eqv 10 wp i * eqv 6 bp b) (p : ℕ → E) :
    Bool8.linkWeight 10 l p = eqPt 6 bp (drop 13 p) * eqPt 10 wp p * eqv 3 (drop 10 p) 7 := by
  rw [Bool8.linkWeight, block_bits, h, sum_pair, sum_pair, sum_mul_sum]
  exact congrArg (· * _) (sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring)
theorem word_pow {b : ℕ} (hb : b < 64) : word (2 ^ b) = word 2 ^ b := by
  induction b with
  | zero => rw [pow_zero, pow_zero, word_one]
  | succ b ih =>
    have all : ∀ b < 63, km (2 ^ b) 2 = 2 ^ (b + 1) := by decide +kernel
    rw [← all b (by omega), word_km, ih (by omega), pow_succ]
omit [CharP E 2] in
theorem sum_powers (x : E) (q : ℕ → E) : ∀ n, ∑ b ∈ range (2 ^ n), eqv n q b * x ^ b = ∏ k ∈ range n, (1 + q k * (1 + x ^ 2 ^ k))
  | 0 => by simp [eqv]
  | n + 1 => by
    rw [sum_double, prod_range_succ, ← sum_powers x q n, sum_congr rfl fun j _ =>
      show eqv n q j * x ^ (2 ^ n + j) = eqv n q j * x ^ j * x ^ 2 ^ n by ring, ← sum_mul]
    ring
variable [Algebra K E]
theorem linkWeight_mu (l : Link E) {cw : ℕ → E}
    (h : l.wt = fun b i => if 1008 ≤ i then eqv 4 cw (i - 1008) * algebraMap K E (word (2 ^ b)) else 0) (p : ℕ → E) :
    Bool8.linkWeight 10 l p = (∏ k ∈ range 6, (1 + p (13 + k) * (1 + algebraMap K E (word 2) ^ 2 ^ k))) *
      (eqv 9 (drop 4 p) 511 * eqPt 4 cw p) := by
  have a : ∑ j ∈ range (2 ^ 10), eqv 10 p j * (if 1008 ≤ j then eqv 4 cw (j - 1008) else 0) =
      eqv 6 (drop 4 p) 63 * eqPt 4 cw p := by
    rw [show 2 ^ 10 = 1008 + 2 ^ 4 from rfl, sum_range_add, sum_eq_zero fun j hj => by
      rw [if_neg (by have := mem_range.1 hj; omega), mul_zero], zero_add, sum_pair, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos (by omega), Nat.add_sub_cancel_left, show eqv 10 p (1008 + j) = eqv 4 p j * eqv 6 (drop 4 p) 63 from
      FrontProof.eqv_split 4 6 p 63 (mem_range.1 hj)]
    ring
  have b : eqv 9 (drop 4 p) 511 = eqv 6 (drop 4 p) 63 * eqv 3 (drop 10 p) 7 :=
    (FrontProof.eqv_split 6 3 (drop 4 p) 7 (x := 63) (by norm_num)).trans
      (congrArg (fun q => _ * eqv 3 q 7) (funext fun i => congrArg p (by omega)))
  rw [Bool8.linkWeight, block_bits, h, b, ← sum_powers _ (fun k => p (13 + k)) 6, mul_right_comm (eqv 6 _ _), ← a, ← mul_assoc,
    sum_mul_sum]
  refine congrArg (· * _) (sum_congr rfl fun b hb => sum_congr rfl fun j _ => ?_)
  simp only
  rw [word_pow (mem_range.1 hb), map_pow]
  split
  · show eqv 6 (drop 13 p) b * _ * _ = eqv 6 (drop 13 p) b * _ * _
    ring
  · simp

end Refine.Flat.Forms
