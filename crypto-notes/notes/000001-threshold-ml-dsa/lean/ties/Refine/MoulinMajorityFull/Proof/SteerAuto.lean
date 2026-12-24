import Shared.Gauss.Text
namespace Refine.MoulinMajorityFull.Steer
open Finset
open Shared.Gauss (times conj)

def Ball (c : ℕ → ℤ) : Prop := (∀ i < 256, |c i| ≤ 1) ∧ #{i ∈ range 256 | c i ≠ 0} ≤ 49

def term (c : ℕ → ℤ) (k j : ℕ) : ℤ := if j + k < 256 then c j * c (j + k) else -(c j * c (j + k - 256))
theorem term_zero {c : ℕ → ℤ} {j : ℕ} (h : c j = 0) (k : ℕ) : term c k j = 0 := by simp [term, h]
def auto (c : ℕ → ℤ) (k n : ℕ) : ℤ := ∑ j ∈ range n, term c k j
theorem times_conj (f : Fin 256 → ℤ) (j : Fin 256) :
    times f (conj f) j = ∑ i : Fin 256, f i * if i.val + j.val < 256 then f (j + i) else -f (j + i) := by
  rw [times, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun i _ => ?_
  have := i.2; have := j.2
  simp only [Equiv.neg_apply, sub_neg_eq_add, conj, neg_neg, neg_eq_zero]
  by_cases hi : i = 0
  · subst hi; simp [mul_comm]
  · have h1 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have e : (-i).val = 256 - i.val := by rw [Fin.neg_def]; simp only; omega
    rw [if_neg hi]
    by_cases h : i.val + j.val < 256
    · rw [if_pos h, if_neg (by rw [Fin.le_def, e]; omega)]; ring
    · rw [if_neg h, if_pos (by rw [Fin.le_def, e]; omega)]; ring
theorem auto_eq (c : ℕ → ℤ) (k : Fin 256) : auto c k 256 = times (fun i => c i) (conj fun i => c i) k := by
  rw [times_conj, auto, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have := j.2; have := k.2
  rw [term, Fin.val_add]
  split
  · rw [show (k.val + j.val) % 256 = j + k by omega]
  · rw [show (k.val + j.val) % 256 = j + k - 256 by omega, mul_neg]

theorem term_abs {c : ℕ → ℤ} (h : Ball c) {k j : ℕ} (hk : k < 256) (hj : j < 256) : |term c k j| ≤ 1 := by
  have a (i : ℕ) (hi : i < 256) : |c j * c i| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (h.1 j hj) (abs_nonneg _) (h.1 i hi)
  unfold term; split
  · exact a _ ‹_›
  · rw [abs_neg]; exact a _ (by omega)
theorem auto_abs {c : ℕ → ℤ} (h : Ball c) {k n : ℕ} (hk : k < 256) (hn : n ≤ 256) : |auto c k n| ≤ 49 := by
  rw [auto, ← sum_filter_of_ne (p := fun j => c j ≠ 0) fun j _ e z => e (term_zero z k)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun j hj => ?_).trans ?_)
  · exact term_abs h hk ((mem_range.1 (mem_filter.1 hj).1).trans_le hn)
  · rw [nsmul_one]
    exact_mod_cast (card_le_card (filter_subset_filter _ (range_subset_range.2 hn))).trans h.2

def energy (e : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Ico 1 n, e k ^ 2
theorem energy_one (e : ℕ → ℤ) : energy e 1 = 0 := by simp [energy]
theorem energy_succ (e : ℕ → ℤ) {n : ℕ} (h : 1 ≤ n) : energy e (n + 1) = energy e n + e n ^ 2 := sum_Ico_succ_top h _
theorem energy_bounds {e : ℕ → ℤ} {n : ℕ} (h : ∀ k < n, |e k| ≤ 49) : 0 ≤ energy e n ∧ energy e n ≤ n * 2401 := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, (sum_le_card_nsmul _ _ 2401 fun k hk => ?_).trans ?_⟩
  · rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (h k (mem_Ico.1 hk).2) 2).trans (by norm_num)
  · rw [Nat.card_Ico, nsmul_eq_mul]; gcongr; omega
end Refine.MoulinMajorityFull.Steer
