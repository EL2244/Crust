import Rime.Proof.Lemmas.Gaussian.RsdEnRho

open Finset

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 10000

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)

lemma abs_ball {τ : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball τ) (k : Fin 256) : |c k| = c k ^ 2 := by
  rcases (mem_ball.1 hc).1 k with h | h | h <;> simp [h]

lemma sumabs_ball {τ : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball τ) : ∑ k, |c k| = τ := by
  simp only [abs_ball hc]; exact sumsq_ball hc

lemma sum_abs_acZ (c : Fin 256 → ℤ) : ∑ m, |acZ c m| ≤ (∑ k, |c k|) ^ 2 := by
  have h1 : ∀ m, |acZ c m| ≤ ∑ k, |c (m + k)| * |c k| := by
    intro m
    unfold acZ
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [abs_mul, abs_mul]
    have : |eps m k| = 1 := by unfold eps; split_ifs <;> simp
    rw [this, one_mul]
  calc ∑ m, |acZ c m| ≤ ∑ m, ∑ k, |c (m + k)| * |c k| := Finset.sum_le_sum fun m _ => h1 m
    _ = ∑ k, (∑ m, |c (m + k)|) * |c k| := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, (∑ i, |c i|) * |c k| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ => rfl
    _ = _ := by rw [← Finset.mul_sum, sq]

lemma acZ_zero {τ : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball τ) : acZ c 0 = τ := by
  unfold acZ
  rw [← sumsq_ball hc]
  exact Finset.sum_congr rfl fun k _ => by simp [eps, sq]

theorem enBound : EnBound := by
  intro τ c hc
  rcases Nat.eq_zero_or_pos τ with h0 | hpos
  · subst h0
    have hz : ∀ k, c k = 0 := by
      intro k
      have := sumsq_ball hc
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).1 this k (mem_univ k)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hk
    unfold EnZ acZ
    simp [hz]
  have hsum : ∑ m ∈ univ.erase (0 : Fin 256), |acZ c m| ≤ (τ : ℤ) ^ 2 - τ := by
    have htot := sum_abs_acZ c
    rw [sumabs_ball hc, ← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 256)), acZ_zero hc] at htot
    rw [abs_of_nonneg (by positivity)] at htot
    linarith
  unfold EnZ
  calc ∑ m ∈ univ.erase (0 : Fin 256), acZ c m ^ 2
      ≤ ∑ m ∈ univ.erase (0 : Fin 256), ((τ : ℤ) - 1) * |acZ c m| := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (acBound τ hpos c hc m (mem_erase.1 hm).1) (abs_nonneg _)
    _ = ((τ : ℤ) - 1) * ∑ m ∈ univ.erase (0 : Fin 256), |acZ c m| := by rw [Finset.mul_sum]
    _ ≤ ((τ : ℤ) - 1) * ((τ : ℤ) ^ 2 - τ) := by
        gcongr
        have : (1 : ℤ) ≤ τ := by exact_mod_cast hpos
        linarith
    _ = _ := by ring

lemma EnZ_half (c : Fin 256 → ℤ) :
    EnZ c = 2 * ∑ m ∈ (univ : Finset (Fin 256)).filter (fun m => 1 ≤ m.val ∧ m.val ≤ 127), acZ c m ^ 2 := by
  set L := (univ : Finset (Fin 256)).filter (fun m => 1 ≤ m.val ∧ m.val ≤ 127)
  set R := (univ : Finset (Fin 256)).filter (fun m => 129 ≤ m.val)
  have hsplit : univ.erase (0 : Fin 256) = L ∪ ({128} ∪ R) := by
    ext m; simp only [mem_erase, mem_univ, and_true, true_and, mem_union, mem_filter, mem_singleton, L, R]
    constructor
    · intro h; have : m.val ≠ 0 := fun h' => h (Fin.ext h'); have := m.isLt
      by_cases h1 : m.val ≤ 127
      · left; omega
      · right; by_cases h2 : m.val = 128
        · left; exact Fin.ext h2
        · right; omega
    · rintro (h | h | h)
      · intro h'; rw [h'] at h; simp at h
      · rw [h]; decide
      · intro h'; rw [h'] at h; simp at h
  have hd1 : Disjoint L ({128} ∪ R) := by
    rw [Finset.disjoint_left]; intro m hm hm'
    simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, L, R] at hm hm'
    rcases hm' with h | h
    · rw [h] at hm; simp at hm
    · omega
  have hd2 : Disjoint ({128} : Finset (Fin 256)) R := by
    rw [Finset.disjoint_left]; intro m hm hm'
    simp only [mem_singleton, mem_filter, mem_univ, true_and, R] at hm hm'
    rw [hm] at hm'; simp at hm'
  have hR : ∑ m ∈ R, acZ c m ^ 2 = ∑ m ∈ L, acZ c m ^ 2 := by
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_filter, mem_univ, true_and, L, R] at hm ⊢
      rw [Fin.val_neg' m]; have := m.isLt; omega
    · intro m hm; simp only [mem_filter, mem_univ, true_and, L, R] at hm ⊢
      rw [Fin.val_neg' m]; have := m.isLt; omega
    · intro m _; simp
    · intro m _; simp
    · intro m hm
      simp only [mem_filter, mem_univ, true_and, R] at hm
      have hm0 : m ≠ 0 := by intro h; rw [h] at hm; simp at hm
      rw [acZ_neg c hm0, neg_sq]
  unfold EnZ
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, acZ_128, hR]
  ring

theorem admIff : AdmIff := by
  intro FILT c
  unfold Adm
  rw [EnZ_half]
  constructor <;> intro h <;> linarith

end Rime.Lemmas.Energy
