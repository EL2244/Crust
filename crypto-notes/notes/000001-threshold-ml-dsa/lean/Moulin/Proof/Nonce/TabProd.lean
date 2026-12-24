import Moulin.Proof.Nonce.TabVec

open Finset

namespace Moulin.Proof.Nonce.Htab

def coef3 (nA nG : ℕ) (a g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range nA, ∑ k ∈ range nA, ∑ j ∈ range nG, if i + j + k = n then a i * g j * a k else 0

theorem vsum_mul3 (W nA nG : ℕ) (a g : ℕ → ℕ) :
    vsum W nA a * vsum W nA a * vsum W nG g = vsum W (2 * nA + nG) (coef3 nA nG a g) := by
  have lhs : vsum W nA a * vsum W nA a * vsum W nG g =
      ∑ i ∈ range nA, ∑ k ∈ range nA, ∑ j ∈ range nG, a i * g j * a k * 2 ^ (W * (i + j + k)) := by
    unfold vsum
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_add, mul_add, pow_add, pow_add]; ring
  rw [lhs]
  unfold vsum coef3
  simp only [sum_mul]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.2 (by simp only [mem_range] at *; omega))]

lemma coef3_le (nA nG : ℕ) (a g : ℕ → ℕ) (Bg : ℕ) (hg : ∀ j < nG, g j ≤ Bg) (n : ℕ) :
    coef3 nA nG a g n ≤ (∑ i ∈ range nA, a i) ^ 2 * Bg := by
  have h1 : ∀ i ∈ range nA, ∀ k ∈ range nA,
      ∑ j ∈ range nG, (if i + j + k = n then a i * g j * a k else 0) ≤ a i * a k * Bg := by
    intro i _ k _
    rcases Nat.lt_or_ge n (i + k) with h | h
    · rw [sum_eq_zero fun j _ => if_neg (by omega)]; exact Nat.zero_le _
    · by_cases hj : n - i - k < nG
      · rw [sum_eq_single_of_mem (n - i - k) (mem_range.2 hj) (fun j _ hne => if_neg (by omega)),
          if_pos (by omega)]
        calc a i * g (n - i - k) * a k = a i * a k * g (n - i - k) := by ring
          _ ≤ a i * a k * Bg := Nat.mul_le_mul_left _ (hg _ hj)
      · rw [sum_eq_zero fun j hj' => if_neg (by have := mem_range.1 hj'; omega)]; exact Nat.zero_le _
  unfold coef3
  calc ∑ i ∈ range nA, ∑ k ∈ range nA, ∑ j ∈ range nG, (if i + j + k = n then a i * g j * a k else 0)
      ≤ ∑ i ∈ range nA, ∑ k ∈ range nA, a i * a k * Bg :=
        sum_le_sum fun i hi => sum_le_sum fun k hk => h1 i hi k hk
    _ = (∑ i ∈ range nA, a i) ^ 2 * Bg := by
        rw [sq, sum_mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by rw [sum_mul]

lemma coef3_pairs (nA nG : ℕ) (a g : ℕ → ℕ) (n : ℕ) :
    coef3 nA nG a g n = ∑ i ∈ range nA, ∑ k ∈ range nA,
      if i + k ≤ n ∧ n - i - k < nG then a i * g (n - i - k) * a k else 0 := by
  unfold coef3
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [sum_eq_single_of_mem (n - i - k) (mem_range.2 h.2) (fun j _ hne => if_neg (by omega)),
      if_pos (by omega)]
  · exact sum_eq_zero fun j hj => if_neg (by have := mem_range.1 hj; omega)

theorem central_eq {W nA nG : ℕ} {a g : ℕ → ℕ} (hW : 0 < W) (Bg : ℕ) (hg : ∀ j < nG, g j ≤ Bg)
    (hc : (∑ i ∈ range nA, a i) ^ 2 * Bg < 2 ^ W) (n : ℕ) (hn : n < 2 * nA + nG) :
    ((vsum W nA a * vsum W nA a * vsum W nG g) >>> (W * n)) % 2 ^ W = coef3 nA nG a g n := by
  rw [vsum_mul3, vsum_digit hW (fun m _ => lt_of_le_of_lt (coef3_le nA nG a g Bg hg m) hc), if_pos hn]

end Moulin.Proof.Nonce.Htab
