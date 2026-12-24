import MoulinMajority.Strong.Proof.Plan
import Common.Tools.ChallengeLaw
import Common.Tools.Challenge
/-! # The filter on challenges passes with a constant chance -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Finset
open Shared.Gauss (times conj)
open scoped ENNReal
set_option exponentiation.threshold 500

theorem mem_Ball {c : Fin 256 → ℤ} : c ∈ Ball ↔ (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ #{i | c i ≠ 0} = 49 := by
  simp only [Ball, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton]
attribute [local irreducible] Ball sampleInBall
set_option linter.constructorNameAsVariable false
def flip (a : Fin 256) (c : Fin 256 → ℤ) : Fin 256 → ℤ := update c a (-c a)
theorem flip_flip (a c) : flip a (flip a c) = c := by simp [flip]
theorem flip_mem (a) {c} (h : c ∈ Ball) : flip a c ∈ Ball := by
  rw [mem_Ball] at h ⊢
  refine ⟨fun i => ?_, h.2 ▸ congrArg card (filter_congr fun i _ => ?_)⟩
  · by_cases e : i = a
    · subst e; rw [flip, update_self]; rcases h.1 i with h | h | h <;> simp [h]
    · rw [flip, update_of_ne e]; exact h.1 i
  · by_cases e : i = a
    · subst e; simp [flip]
    · rw [flip, update_of_ne e]
theorem sum_odd (a) (g : (Fin 256 → ℤ) → ℤ) (h : ∀ c, g (flip a c) = -g c) : ∑ c ∈ Ball, g c = 0 := by
  have : ∑ c ∈ Ball, g c = ∑ c ∈ Ball, g (flip a c) :=
    sum_nbij' (flip a) (flip a) (fun _ => flip_mem a) (fun _ => flip_mem a) (fun c _ => flip_flip a c) (fun c _ => flip_flip a c)
      fun c _ => by rw [flip_flip]
  simp only [h, sum_neg_distrib] at this
  omega
def sgn (k e : Fin 256) : ℤ := (if e ≤ k then 1 else -1) * if e = 0 then 1 else -1
theorem sgn_sq (k e) : sgn k e * sgn k e = 1 := by unfold sgn; split_ifs <;> rfl
theorem times_conj (c : Fin 256 → ℤ) (k) : times c (conj c) k = ∑ e, sgn k e * (c (k - e) * c (-e)) := by
  refine sum_congr rfl fun e _ => ?_
  unfold sgn conj
  split_ifs with a b b <;> simp [*]
theorem flip_four {a i j k l : Fin 256} (c : Fin 256 → ℤ) (hi : i = a) (hj : j ≠ a) (hk : k ≠ a) (hl : l ≠ a) :
    flip a c i * flip a c j * (flip a c k * flip a c l) = -(c i * c j * (c k * c l)) := by
  subst hi; simp only [flip, update_self, update_of_ne hj, update_of_ne hk, update_of_ne hl]; ring
theorem cross_zero {k e e' : Fin 256} (k0 : k ≠ 0) (k2 : k + k ≠ 0) (ne : e ≠ e') :
    ∑ c ∈ Ball, c (k - e) * c (-e) * (c (k - e') * c (-e')) = 0 := by
  have a : k - e ≠ -e := fun h => k0 (by rwa [sub_eq_add_neg, add_eq_right] at h)
  by_cases h : k - e' = -e
  · refine sum_odd (k - e) _ fun c => flip_four c rfl a.symm (fun x => ne (sub_right_injective x).symm) fun x => k2 ?_
    have : e' = k + e := by rw [← sub_eq_zero]; rw [← sub_eq_zero] at h; rw [← neg_eq_zero, ← h]; abel
    rw [this, ← sub_eq_zero] at x; rw [← neg_eq_zero, ← x]; abel
  · refine sum_odd (-e) _ fun c => ?_
    rw [mul_comm (flip _ c _), mul_comm (c _)]
    exact flip_four c rfl a h fun x => ne (neg_injective x).symm
def lag (c : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ e, c (k - e) ^ 2 * c (-e) ^ 2
theorem sum_square {k : Fin 256} (k0 : k ≠ 0) (k2 : k + k ≠ 0) : ∑ c ∈ Ball, times c (conj c) k ^ 2 = ∑ c ∈ Ball, lag c k := by
  simp only [times_conj, sq, sum_mul_sum, lag]
  rw [sum_comm, sum_comm (s := Ball)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm, sum_eq_single e (fun e' _ ne => ?_) fun h => (h (mem_univ _)).elim]
  · refine sum_congr rfl fun c _ => ?_
    linear_combination (c (k - e) * c (-e)) ^ 2 * sgn_sq k e
  · have := cross_zero k0 k2 ne.symm
    rw [← mul_zero (sgn k e * sgn k e'), ← this, mul_sum]
    exact sum_congr rfl fun c _ => by ring
theorem lag_neg (c k) : lag c (-k) = lag c k := by
  refine (Equiv.sum_comp (Equiv.subRight k) _).symm.trans (sum_congr rfl fun e _ => ?_)
  simp only [Equiv.subRight_apply]
  rw [show -k - (e - k) = -e by abel, neg_sub, mul_comm]
theorem sides_lag {c} (h : c ∈ Ball) : sides (lag c) ≤ 1176 := by
  obtain ⟨t, w⟩ := mem_Ball.1 h
  have u (i) : c i ^ 2 = if c i ≠ 0 then 1 else 0 := by rcases t i with h | h | h <;> simp [h]
  have s : ∑ i, c i ^ 2 = 49 := by simp only [u]; rw [sum_boole, w]; rfl
  have s' : ∑ e, c (-e) ^ 2 = 49 := (Equiv.sum_comp (Equiv.neg _) fun i => c i ^ 2).trans s
  have all : ∑ k, lag c k = 49 * 49 := by
    unfold lag; rw [sum_comm]
    simp only [← sum_mul]
    have (e : Fin 256) : ∑ k, c (k - e) ^ 2 = 49 := (Equiv.sum_comp (Equiv.subRight e) fun i => c i ^ 2).trans s
    simp only [this, ← mul_sum, s']
  have zero : lag c 0 = 49 := by
    rw [← s']; refine sum_congr rfl fun e _ => ?_
    rw [zero_sub, u]; split_ifs <;> rfl
  have pos (k) : 0 ≤ lag c k := sum_nonneg fun _ _ => by positivity
  let K (k : Fin 256) : Prop := 1 ≤ k.val ∧ k.val ≤ 127
  have cut (k : Fin 256) : (if k = 0 then lag c k else 0) + (if K k then lag c k else 0) + (if K (-k) then lag c k else 0) ≤ lag c k := by
    have : ∀ k : Fin 256, (k = 0 → ¬ (1 ≤ k.val ∧ k.val ≤ 127) ∧ ¬ (1 ≤ (-k).val ∧ (-k).val ≤ 127)) ∧
      ((1 ≤ k.val ∧ k.val ≤ 127) → ¬ (1 ≤ (-k).val ∧ (-k).val ≤ 127)) := by decide +kernel
    have := this k; have := pos k
    split_ifs <;> omega
  have := sum_le_sum fun k (_ : k ∈ univ) => cut k
  rw [all, sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), zero,
    ← Equiv.sum_comp (Equiv.neg _) fun k => if K (-k) then lag c k else 0] at this
  simp only [Equiv.neg_apply, neg_neg, lag_neg] at this
  rw [sides, sum_filter]
  change ∑ k, (if K k then lag c k else 0) ≤ _
  omega
theorem ball_fails : #{c ∈ Ball | ¬ Filter c} * 1251 ≤ #Ball * 1176 := by
  have a : ∑ c ∈ Ball, sides (times c (conj c) · ^ 2) = ∑ c ∈ Ball, sides (lag c) := by
    unfold sides
    rw [sum_comm, sum_comm (s := Ball)]
    refine sum_congr rfl fun k hk => ?_
    have : ∀ k : Fin 256, 1 ≤ k.val ∧ k.val ≤ 127 → k ≠ 0 ∧ k + k ≠ 0 := by decide +kernel
    exact sum_square (this k (mem_filter.1 hk).2).1 (this k (mem_filter.1 hk).2).2
  have b : ∑ c ∈ Ball, sides (lag c) ≤ #Ball * 1176 := by simpa using sum_le_card_nsmul _ _ _ fun c hc => sides_lag hc
  have d : (#{c ∈ Ball | ¬ Filter c} * 1251 : ℤ) ≤ ∑ c ∈ Ball, sides (times c (conj c) · ^ 2) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun c => ¬ Moulin.Proof.Filter c) _) fun c _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    simpa using card_nsmul_le_sum _ _ (1251 : ℤ) fun c hc => by have := (mem_filter.1 hc).2; unfold Moulin.Proof.Filter at this; omega
  exact_mod_cast d.trans (a.trans_le b)
theorem passing : Passing := by
  have h := event_le_add_excess ballLaw (PMF.uniformOfFinset Ball Ball_nonempty) {c | ¬ Filter c}
  rw [excess_comm, ballLaw, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply] at h
  refine h.trans ((add_le_add ?_ excess_ballLaw).trans (?_ : ENNReal.ofReal (1176 / 1251) + _ ≤ _))
  · rw [PMF.toOuterMeasure_uniformOfFinset_apply, ENNReal.div_le_iff (by exact_mod_cast Ball_nonempty.card_pos.ne') (by simp),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (#{c ∈ Ball | ¬ Filter c} : ℝ) * 1251 ≤ #Ball * 1176 := by exact_mod_cast ball_fails
    simp only [Set.mem_ofPred_eq]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; rw [mul_comm (1176 : ℝ)]; convert this
  · rw [show (1 / 2 ^ 400 : ℝ≥0∞) = .ofReal (1 / 2 ^ 400) by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp,
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 / 2 ^ 400 : ℝ) ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith [show (1176 / 1251 + 1 / 2 ^ 20 : ℝ) ≤ 0.9401 by norm_num]
end MoulinMajority.Strong
