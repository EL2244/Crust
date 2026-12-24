import Mathlib

open Finset

namespace Rime.Lemmas.SampleInBall

def weight (c : Fin 256 → ℤ) : ℕ := #{k | c k ≠ 0}

def ball (w : ℕ) : Finset (Fin 256 → ℤ) :=
  {c ∈ Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ) | weight c = w}

theorem mem_ball {w : ℕ} {c : Fin 256 → ℤ} :
    c ∈ ball w ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ weight c = w := by
  simp [ball, Fintype.mem_piFinset]

end Rime.Lemmas.SampleInBall

open Finset

set_option linter.constructorNameAsVariable false

namespace Rime.Lemmas.SampleInBall

theorem support_mem_powersetCard {w : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball w) :
    ({k | c k ≠ 0} : Finset (Fin 256)) ∈ powersetCard w (univ : Finset (Fin 256)) := by
  rw [mem_ball, weight] at hc
  rw [mem_powersetCard]
  exact ⟨subset_univ _, hc.2⟩

theorem sum_ball_prod (w : ℕ) (g : Fin 256 → ℤ → ℝ) :
    ∑ c ∈ ball w, ∏ k, g k (c k) =
      ∑ S ∈ powersetCard w (univ : Finset (Fin 256)),
        ∏ k, (if k ∈ S then g k (-1) + g k 1 else g k 0) := by
  rw [← sum_fiberwise_of_maps_to (s := ball w) (t := powersetCard w (univ : Finset (Fin 256)))
    (g := fun c => ({k | c k ≠ 0} : Finset (Fin 256)))]
  · refine sum_congr rfl fun S hS => ?_
    have hcard : #S = w := (mem_powersetCard.1 hS).2
    have hset : ({c ∈ ball w | ({k | c k ≠ 0} : Finset (Fin 256)) = S}) =
        Fintype.piFinset fun k => if k ∈ S then ({-1, 1} : Finset ℤ) else {0} := by
      ext c
      simp only [mem_filter, mem_ball, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨hv, -⟩, hs⟩ k
        have hk : k ∈ S ↔ c k ≠ 0 := by rw [← hs]; simp
        by_cases h : k ∈ S
        · have := hk.1 h
          rcases hv k with h1 | h1 | h1 <;> simp_all
        · have : c k = 0 := by by_contra h'; exact h (hk.2 h')
          simp [h, this]
      · intro h
        have hs : ({k | c k ≠ 0} : Finset (Fin 256)) = S := by
          ext k
          have := h k
          by_cases hk : k ∈ S
          · simp only [hk, if_true, mem_insert, mem_singleton] at this
            rcases this with h1 | h1 <;> simp [h1, hk]
          · simp only [hk, if_false, mem_singleton] at this
            simp [this, hk]
        refine ⟨⟨fun k => ?_, by rw [weight, hs, hcard]⟩, hs⟩
        have := h k
        by_cases hk : k ∈ S
        · simp only [hk, if_true, mem_insert, mem_singleton] at this
          tauto
        · simp only [hk, if_false, mem_singleton] at this
          tauto
    rw [hset, ← prod_univ_sum]
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ S <;> simp [hk]
  · exact fun c => support_mem_powersetCard

theorem sum_ball_exp (w : ℕ) (t : Fin 256 → ℝ) :
    ∑ c ∈ ball w, Real.exp (∑ k, (c k : ℝ) * t k) =
      2 ^ w * ∑ S ∈ powersetCard w (univ : Finset (Fin 256)), ∏ k ∈ S, Real.cosh (t k) := by
  simp_rw [Real.exp_sum]
  rw [sum_ball_prod w fun k j => Real.exp ((j : ℝ) * t k), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hcard : #S = w := (mem_powersetCard.1 hS).2
  have : ∀ k, (if k ∈ S then Real.exp (((-1 : ℤ) : ℝ) * t k) + Real.exp (((1 : ℤ) : ℝ) * t k)
      else Real.exp (((0 : ℤ) : ℝ) * t k)) = if k ∈ S then 2 * Real.cosh (t k) else 1 := by
    intro k
    by_cases hk : k ∈ S
    · simp only [hk, if_true, Real.cosh_eq]
      push_cast
      rw [one_mul, neg_one_mul]
      ring
    · simp [hk]
  simp_rw [this]
  rw [Fintype.prod_ite_mem, prod_mul_distrib, prod_const, hcard]

theorem card_ball (w : ℕ) : (ball w).card = Nat.choose 256 w * 2 ^ w := by
  have h := sum_ball_exp w fun _ => 0
  simp only [mul_zero, sum_const_zero, Real.exp_zero, sum_const, nsmul_eq_mul, mul_one,
    Real.cosh_zero, prod_const_one, card_powersetCard, card_univ, Fintype.card_fin] at h
  rw [mul_comm] at h
  exact_mod_cast h

theorem ball_nonempty {w : ℕ} (hw : w ≤ 256) : (ball w).Nonempty := by
  rw [← card_pos, card_ball]
  exact Nat.mul_pos (Nat.choose_pos hw) (by positivity)

theorem cosh_le_interp (t R l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (h : t ^ 2 = l * R ^ 2) :
    Real.cosh t ≤ (1 - l) + l * Real.cosh R := by
  refine hasSum_le ?_ (Real.hasSum_cosh t)
    ((hasSum_ite_eq 0 (1 - l)).add ((Real.hasSum_cosh R).mul_left l))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : l ^ n ≤ l := pow_le_of_le_one hl0 hl1 hn.ne'
    have h2 : t ^ (2 * n) = l ^ n * R ^ (2 * n) := by rw [pow_mul, h, mul_pow, ← pow_mul]
    have h3 : 0 ≤ R ^ (2 * n) := by rw [pow_mul]; positivity
    rw [if_neg hn.ne', zero_add, h2, ← mul_div_assoc]
    gcongr

end Rime.Lemmas.SampleInBall
