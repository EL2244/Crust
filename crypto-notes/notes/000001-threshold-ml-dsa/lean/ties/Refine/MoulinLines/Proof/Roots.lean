import Refine.MoulinLines.Proof.Base
/-! # Roots of unity in reversed order -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

/-! ## Reversed bits -/
theorem reversed_lt (n u : ℕ) : reversed n u < 2 ^ n := by
  induction n generalizing u with
  | zero => simp [reversed]
  | succ n ih =>
    have h := ih (u / 2)
    rw [reversed, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one u with e | e <;> rw [e] <;> omega
theorem reversed_zero (n : ℕ) : reversed n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reversed, ih]
theorem reversed_add {d i : ℕ} (k : ℕ) (hi : i < 2 ^ d) : reversed (d + k) i = 2 ^ k * reversed d i := by
  induction d generalizing i with
  | zero => obtain rfl : i = 0 := by omega
            simp [reversed_zero]
  | succ d ih => rw [Nat.add_right_comm, reversed, reversed, ih (by rw [pow_succ] at hi; omega)]; ring
theorem reversed_top {d i : ℕ} (hi : i < 2 ^ d) : reversed (d + 1) (2 ^ d + i) = 2 * reversed d i + 1 := by
  induction d generalizing i with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ d ih =>
    rw [pow_succ] at hi
    rw [reversed, show (2 ^ (d + 1) + i) / 2 = 2 ^ d + i / 2 by rw [pow_succ]; omega,
      show (2 ^ (d + 1) + i) % 2 = i % 2 by rw [pow_succ]; omega, ih (by omega), reversed]
    ring

/-! ## Roots -/
theorem half_exponent {n : ℕ} (h : n + 1 ≤ 17) : (P - 1) / 2 ^ (n + 1) * 2 = (P - 1) / 2 ^ n :=
  (by decide : ∀ n < 17, (P - 1) / 2 ^ (n + 1) * 2 = (P - 1) / 2 ^ n) n h
theorem root_sq {n : ℕ} (h : n + 1 ≤ 17) : root (n + 1) ^ 2 = root n := by rw [root, root, ← pow_mul, half_exponent h]
theorem root_one : root 1 = -1 := by
  show (7 : ZMod 16476570255361) ^ 8238285127680 = -1
  reduce_mod_char
theorem root_zero : root 0 = 1 := by rw [← root_sq (by omega), root_one, neg_one_sq]
theorem root_pow {n e : ℕ} (h : n + e ≤ 17) : root (n + e) ^ 2 ^ e = root n := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', pow_mul, ← add_assoc, root_sq (n := n + e) h, ih (by omega)]
theorem root_half {n : ℕ} (h : n + 1 ≤ 17) : root (n + 1) ^ 2 ^ n = -1 := by
  rw [add_comm, root_pow (by omega), root_one]
theorem root_primitive {n : ℕ} (h : n ≤ 17) : IsPrimitiveRoot (root n) (2 ^ n) := by
  cases n with
  | zero => rw [root_zero]; exact IsPrimitiveRoot.one
  | succ n =>
    have e : orderOf (root (n + 1)) = 2 ^ (n + 1) := orderOf_eq_prime_pow (by rw [root_half h]; decide)
      (by rw [pow_succ, pow_mul, root_half h, neg_one_sq])
    exact e ▸ IsPrimitiveRoot.orderOf _
theorem root_ne_zero (n : ℕ) : root n ≠ 0 := pow_ne_zero _ (by decide : (7 : ZMod 16476570255361) ≠ 0)
/-- The point at which slot u of a transform of length 2^n evaluates. -/
def node (n u : ℕ) : Fp := root n ^ reversed n u
theorem node_ne_zero (n u : ℕ) : node n u ≠ 0 := pow_ne_zero _ (root_ne_zero n)
theorem node_sq {n : ℕ} (h : n + 1 ≤ 17) (u : ℕ) : node (n + 1) u ^ 2 = node n (u / 2) := by
  rw [node, node, reversed, pow_add, mul_pow, pow_mul, root_half h, ← root_sq h, pow_right_comm, neg_one_sq, one_pow, one_mul,
    pow_right_comm]
theorem node_even (n i : ℕ) : node (n + 1) (2 * i) = root (n + 1) ^ reversed n i := by
  rw [node, reversed, Nat.mul_mod_right, mul_zero, zero_add, Nat.mul_div_cancel_left _ two_pos]
theorem node_odd {n : ℕ} (h : n + 1 ≤ 17) (i : ℕ) : node (n + 1) (2 * i + 1) = -node (n + 1) (2 * i) := by
  rw [node_even, node, reversed, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, mul_one, pow_add,
    root_half h, neg_one_mul]
theorem node_pow {n e : ℕ} (h : n ≤ 17) (he : e ≤ n) (u : ℕ) : node n u ^ 2 ^ e = node (n - e) (u / 2 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih (by omega), show n - e = n - (e + 1) + 1 by omega, node_sq (by omega), Nat.div_div_eq_div_mul]
/-- Entry i of the table splits block i at each layer d that has such a block. -/
theorem table_node {n d i : ℕ} (h : n ≤ 17) (hd : d < n) (hi : i < 2 ^ d) : root n ^ reversed (n - 1) i = node (d + 1) (2 * i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = d + 1 + k := ⟨n - (d + 1), by omega⟩
  rw [show d + 1 + k - 1 = d + k by omega, reversed_add k hi, pow_mul, root_pow h, node_even]

/-! ## Sums -/
theorem sum_in_pairs (m : ℕ) (f : ℕ → Fp) : ∑ u ∈ range (m * 2), f u = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 2 = m * 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, mul_comm m]; ring
theorem sum_reversed (n : ℕ) (g : ℕ → Fp) : ∑ u ∈ range (2 ^ n), g (reversed n u) = ∑ v ∈ range (2 ^ n), g v := by
  induction n generalizing g with
  | zero => simp [reversed]
  | succ n ih =>
    rw [pow_succ, sum_in_pairs, mul_two, sum_range_add, ← ih g, ← ih fun v => g (2 ^ n + v), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [reversed, reversed, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega,
      show (2 * i + 1) / 2 = i by omega, mul_zero, zero_add, mul_one]
theorem mod_shift {N j y w : ℕ} (hj : j < N) (hy : y < N) : j + y ≡ w [MOD N] ↔ j = (w + N - y) % N := by
  have e : (w + N - y) % N + y ≡ w [MOD N] := by
    refine ((Nat.mod_modEq _ _).add_right y).trans ?_
    rw [show w + N - y + y = w + N by omega]; exact Nat.add_modEq_right
  exact ⟨fun h => (Nat.ModEq.add_right_cancel' y (h.trans e.symm)).eq_of_lt_of_lt hj (Nat.mod_lt _ (by omega)), fun h => h ▸ e⟩
/-- The powers of a primitive root are orthogonal. -/
theorem sum_powers {z : Fp} {N : ℕ} (h : IsPrimitiveRoot z N) (hN : 0 < N) (s w : ℕ) :
    ∑ v ∈ range N, z ^ (v * s) * z⁻¹ ^ (v * w) = if s ≡ w [MOD N] then (N : Fp) else 0 := by
  have z0 : z ≠ 0 := h.ne_zero hN.ne'
  have e : ∀ v, z ^ (v * s) * z⁻¹ ^ (v * w) = (z ^ s * z⁻¹ ^ w) ^ v := fun v => by rw [mul_pow, ← pow_mul', ← pow_mul']
  have one : z ^ s * z⁻¹ ^ w = 1 ↔ s ≡ w [MOD N] := by
    rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ z0), h.eq_orderOf]
    exact (h.isOfFinOrder hN.ne').pow_eq_pow_iff_modEq
  simp only [e]
  split
  · next c => rw [one.2 c]; simp
  · next c =>
    refine (mul_eq_zero.1 ((mul_geom_sum _ N).trans ?_)).resolve_left (sub_ne_zero.2 (mt one.1 c))
    rw [mul_pow, pow_right_comm, pow_right_comm z⁻¹, h.pow_eq_one, h.inv.pow_eq_one, one_pow, one_pow, one_mul, sub_self]
/-- A product of slots is a cyclic convolution. -/
theorem convolve {n w : ℕ} (h : n ≤ 17) (a b : ℕ → Fp) (hw : w < 2 ^ n) :
    gather n (fun u => spread n a u * spread n b u) w = 2 ^ n * ∑ y ∈ range (2 ^ n), a ((w + 2 ^ n - y) % 2 ^ n) * b y := by
  have N0 : 0 < 2 ^ n := Nat.zero_lt_of_lt hw
  unfold gather spread
  rw [sum_reversed n fun v => (∑ j ∈ range (2 ^ n), a j * root n ^ (v * j)) * (∑ y ∈ range (2 ^ n), b y * root n ^ (v * y)) *
    (root n)⁻¹ ^ (v * w), mul_sum]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  have e : ∀ j ∈ range (2 ^ n), ∑ v ∈ range (2 ^ n), a j * root n ^ (v * j) * (b y * root n ^ (v * y)) * (root n)⁻¹ ^ (v * w) =
      if j = (w + 2 ^ n - y) % 2 ^ n then 2 ^ n * (a j * b y) else 0 := fun j hj => by
    have := sum_powers (root_primitive h) N0 (j + y) w
    simp only [mod_shift (mem_range.1 hj) (mem_range.1 hy)] at this
    rw [show (∑ v ∈ range (2 ^ n), a j * root n ^ (v * j) * (b y * root n ^ (v * y)) * (root n)⁻¹ ^ (v * w)) =
      (∑ v ∈ range (2 ^ n), root n ^ (v * (j + y)) * (root n)⁻¹ ^ (v * w)) * (a j * b y) by
        rw [sum_mul]; exact sum_congr rfl fun v _ => by rw [mul_add, pow_add]; ring, this]
    split <;> simp
  rw [sum_congr rfl e, sum_ite_eq', if_pos (mem_range.2 (Nat.mod_lt _ N0))]
end Refine.MoulinLines
