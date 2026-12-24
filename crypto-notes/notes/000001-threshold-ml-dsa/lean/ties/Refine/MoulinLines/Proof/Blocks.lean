import Refine.MoulinLines.Proof.Roots
/-! # The backward sum, block by block -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

/-- The values after the layers that make blocks of s places: each block holds the backward sum of its own slots. -/
def gatherIn (n : ℕ) (f : ℕ → Fp) (s g : ℕ) : Fp :=
  ∑ v ∈ range s, f (g / s * s + v) * (node n (g / s * s + v))⁻¹ ^ (g % s)

section
variable {n e m i j : ℕ} (f : ℕ → Fp)
theorem gatherIn_one (g : ℕ) : gatherIn n f 1 g = f g := by simp [gatherIn, Nat.mod_one]
theorem gatherIn_all {g : ℕ} (hg : g < 2 ^ n) : gatherIn n f (2 ^ n) g = gather n f g := by
  simp only [gatherIn, gather, Nat.div_eq_of_lt hg, Nat.mod_eq_of_lt hg, zero_mul, zero_add, node, pow_mul, inv_pow]
theorem gatherIn_at (hj : j < m) :
    gatherIn n f m (m * i + j) = ∑ v ∈ range m, f (m * i + v) * (node n (m * i + v))⁻¹ ^ j := by
  rw [gatherIn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero, mul_comm i]
theorem gatherIn_halves (hj : j < m) {k : ℕ} (hk : k < 2 * m) :
    gatherIn n f (2 * m) (2 * m * i + k) = ∑ v ∈ range m, f (2 * m * i + v) * (node n (2 * m * i + v))⁻¹ ^ k +
      ∑ v ∈ range m, f (2 * m * i + (m + v)) * (node n (2 * m * i + (m + v)))⁻¹ ^ k ∧
    gatherIn n f m (2 * m * i + j) = ∑ v ∈ range m, f (2 * m * i + v) * (node n (2 * m * i + v))⁻¹ ^ j ∧
    gatherIn n f m (2 * m * i + (m + j)) =
      ∑ v ∈ range m, f (2 * m * i + (m + v)) * (node n (2 * m * i + (m + v)))⁻¹ ^ j := by
  have e1 : 2 * m * i = m * (2 * i) := by ring
  have e2 (x : ℕ) : 2 * m * i + (m + x) = m * (2 * i + 1) + x := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [gatherIn_at f hk]
    conv_lhs => rw [show range (2 * m) = range (m + m) by rw [two_mul], sum_range_add]
  · rw [e1, gatherIn_at f hj]
  · simp only [e2]; rw [gatherIn_at f hj]
theorem gatherIn_low (hj : j < m) : gatherIn n f (2 * m) (2 * m * i + j) =
    gatherIn n f m (2 * m * i + j) + gatherIn n f m (2 * m * i + (m + j)) := by
  obtain ⟨a, b, c⟩ := gatherIn_halves (n := n) (i := i) f hj (k := j) (by omega)
  rw [a, b, c]
theorem gatherIn_high (h : n ≤ 17) (he : e < n) (hm : m = 2 ^ e) (hi : i < 2 ^ (n - 1 - e)) (hj : j < m) :
    gatherIn n f (2 * m) (2 * m * i + (m + j)) = (root n)⁻¹ ^ reversed (n - 1) i *
      (gatherIn n f m (2 * m * i + j) - gatherIn n f m (2 * m * i + (m + j))) := by
  obtain ⟨a, b, c⟩ := gatherIn_halves (n := n) (i := i) f hj (k := m + j) (by omega)
  have d : n - e = n - 1 - e + 1 := by omega
  have p (b v : ℕ) (hv : v < m) : node n (m * b + v) ^ m = node (n - 1 - e + 1) b := by
    conv_lhs => rw [hm, node_pow h he.le, ← hm]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero, d]
  have p0 (v : ℕ) (hv : v < m) : (node n (2 * m * i + v))⁻¹ ^ m = (node (n - 1 - e + 1) (2 * i))⁻¹ := by
    rw [inv_pow, show 2 * m * i = m * (2 * i) by ring, p _ _ hv]
  have p1 (v : ℕ) (hv : v < m) : (node n (2 * m * i + (m + v)))⁻¹ ^ m = -(node (n - 1 - e + 1) (2 * i))⁻¹ := by
    rw [inv_pow, show 2 * m * i + (m + v) = m * (2 * i + 1) + v by ring, p _ _ hv, node_odd (by omega), inv_neg]
  rw [a, b, c, inv_pow (root n), table_node h (by omega) hi, mul_sub, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun v hv => ?_
  · rw [pow_add, p0 v (mem_range.1 hv)]; ring
  · rw [pow_add, p1 v (mem_range.1 hv)]; ring
end
end Refine.MoulinLines
