import Rime.Proof.Lemmas.Sampler.JointVec
import Ml87.Glaze.Rime.Proof.Lemmas.Sampler.Hop
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Lanes` at the constants of ML-DSA-87.
/-! # Four lanes of Rime's sampler -/
noncomputable section
namespace Glaze.Game.Fixed.Third
open Finset Classical Rime.Lemmas.Sampler Rime.Lemmas.Sampler.Pool
variable (B : Blk)
set_option exponentiation.threshold 3000

theorem bg (g : Fin 44) : Bg B B g = B := ite_self _
theorem free (g : Fin 44) : ∃ a, tieF B B g a = false := by
  by_contra c
  have := tie_own B B g
  rw [filter_true_of_mem fun a _ => by simpa using not_exists.1 c a, card_univ] at this
  have p : 0 < Fintype.card (Own B B g) := Fintype.card_pos
  omega

set_option maxRecDepth 40000 in
theorem per_four (x : ℕ → ℤ) (a : ∀ g : Fin 44, Own B B g) (h : ∃ g : Fin 44, g.val < 4 ∧ tieF B B g (a g) = false) :
    #{p : Fin 309 → Bool | ∀ g : Fin 44, g.val < 4 → fval B B g (a g) (loV g p) = x g} * 2 ^ 2640 ≤
      2 ^ 309 * ∏ g : Fin 44, if g.val < 4 then cnt B B g (a g) (x g) else 2 ^ 60 := by
  choose a₀ h₀ using free B
  obtain ⟨g₀, l₀, t₀⟩ := h
  let a' : ∀ g : Fin 44, Own B B g := fun g => if g.val < 4 then a g else a₀ g
  let x' (n : ℕ) : ℤ := if h : n < 44 ∧ ¬ n < 4 then fval B B ⟨n, h.1⟩ (a₀ _) fun _ => false else x n
  have T : tset B B a' ⊆ (univ.filter fun g : Fin 44 => g.val < 4).erase g₀ := fun g hg => by
    have t := (mem_filter.1 hg).2
    by_cases l : g.val < 4
    · refine mem_erase.2 ⟨fun e => ?_, by simpa using l⟩
      subst e
      simp [a', l, t₀] at t
    · simp [a', l, h₀] at t
  have c : #(tset B B a') ≤ 3 := (card_le_card T).trans (by
    rw [card_erase_of_mem (by simpa using l₀), show #(univ.filter fun g : Fin 44 => g.val < 4) = 4 by decide])
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun p hp => ?_)) ((per_a B B x' a' c).trans
    (Nat.mul_le_mul_left _ (prod_le_prod' fun g _ => ?_)))
  · refine mem_filter.2 ⟨mem_univ _, fun g => ?_⟩
    by_cases l : g.val < 4
    · simp only [a', x', l, if_true, not_true, and_false, dif_neg, not_false_iff]
      exact (mem_filter.1 hp).2 g l
    · simp only [a', x', l, if_false, not_false_iff, and_true, g.isLt, dif_pos]
      exact fval_const B B g _ (h₀ g) _ _
  · by_cases l : g.val < 4
    · simp only [a', x', l, if_true, not_true, and_false, dif_neg, not_false_iff, le_refl]
    · rw [if_neg l]
      exact (card_le_univ _).trans_eq (by simp)

set_option maxRecDepth 40000 in
theorem four_le (x : ℕ → ℤ) :
    (#{ω : Fin (strBits B B) → Bool | (∀ g < 4, (value (extB ω) B B g).1 = x g) ∧ ∃ g < 4, (value (extB ω) B B g).2 = false} : ℝ) /
      2 ^ strBits B B ≤ ∏ g ∈ range 4, PV B (x g) := by
  let Q (a : ∀ g : Fin 44, Own B B g) (p : Fin 309 → Bool) : Prop :=
    (∀ g : Fin 44, g.val < 4 → fval B B g (a g) (loV g p) = x g) ∧ ∃ g : Fin 44, g.val < 4 ∧ tieF B B g (a g) = false
  have e : #{ω : Fin (strBits B B) → Bool | (∀ g < 4, (value (extB ω) B B g).1 = x g) ∧ ∃ g < 4, (value (extB ω) B B g).2 = false} =
      ∑ a, #{p | Q a p} := by
    rw [sum_card_filter Q]
    refine card_equiv (splitEquiv B B) fun ω => ?_
    simp only [mem_filter, mem_univ, true_and, Q, splitEquiv, Equiv.ofBijective_apply, ← tie_split, ← value_split]
    exact and_congr ⟨fun h g l => h g l, fun h g l => h ⟨g, by omega⟩ l⟩
      ⟨fun ⟨g, l, h⟩ => ⟨⟨g, by omega⟩, l, h⟩, fun ⟨g, l, h⟩ => ⟨g, l, h⟩⟩
  have k : (∑ a, #{p | Q a p}) * 2 ^ 2640 ≤
      2 ^ 309 * ∏ g : Fin 44, if g.val < 4 then valCount B (x g) else 2 ^ (105 + B.m.sum) := by
    rw [sum_mul]
    refine (sum_le_sum (g := fun a => 2 ^ 309 * ∏ g : Fin 44, if g.val < 4 then cnt B B g (a g) (x g) else 2 ^ 60) fun a _ => ?_).trans_eq ?_
    · by_cases h : ∃ g : Fin 44, g.val < 4 ∧ tieF B B g (a g) = false
      · exact le_trans (Nat.mul_le_mul_right _ (card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩))
          (per_four B x a h)
      · rw [filter_false_of_mem fun p _ q => h q.2, card_empty, zero_mul]; exact Nat.zero_le _
    · rw [← mul_sum, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
        fun g (a : Own B B g) => if g.val < 4 then cnt B B g a (x g) else 2 ^ 60]
      refine congrArg _ (prod_congr rfl fun g _ => ?_)
      split
      · rw [sum_cnt, bg]
      · rw [sum_const, card_univ, card_own, bg, smul_eq_mul, ← pow_add]; congr 1; omega
  rw [← e, Fin.prod_univ_eq_prod_range (fun g => if g < 4 then valCount B (x g) else 2 ^ (105 + B.m.sum)) 44, show range 44 = range (4 + 40) from rfl,
    prod_range_add, prod_congr rfl fun g hg => if_pos (mem_range.1 hg), prod_congr rfl fun g _ => if_neg (by omega), prod_const,
    card_range] at k
  simp only [PV]
  rw [prod_div_distrib, prod_const, card_range, div_le_div_iff₀ (by positivity) (by positivity), ← Nat.cast_prod]
  generalize #{ω : Fin (strBits B B) → Bool | (∀ g < 4, (value (extB ω) B B g).1 = x g) ∧ ∃ g < 4, (value (extB ω) B B g).2 = false} = q at k ⊢
  generalize ∏ g ∈ range 4, valCount B (x g) = V at k ⊢
  have : q * (2 ^ (105 + B.m.sum)) ^ 4 ≤ V * 2 ^ strBits B B := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos 2640)
    calc _ = q * 2 ^ 2640 * (2 ^ (105 + B.m.sum)) ^ 4 := by ring
      _ ≤ 2 ^ 309 * (V * (2 ^ (105 + B.m.sum)) ^ 40) * (2 ^ (105 + B.m.sum)) ^ 4 := Nat.mul_le_mul_right _ k
      _ = V * (2 ^ 309 * ((2 ^ (105 + B.m.sum)) ^ 40 * (2 ^ (105 + B.m.sum)) ^ 4)) := by ring
      _ = _ := by
        rw [mul_assoc, ← pow_add, ← pow_mul, ← pow_add, ← pow_add, strBits]; congr 2; omega
  exact_mod_cast this

set_option maxRecDepth 40000 in
theorem four_tie : (#{ω : Fin (strBits B B) → Bool | ∀ g < 4, (value (extB ω) B B g).2 = true} : ℝ) / 2 ^ strBits B B ≤ 1 / 2 ^ 144 := by
  let S : Finset (Fin 44) := univ.filter (·.val < 4)
  have e : #{ω : Fin (strBits B B) → Bool | ∀ g < 4, (value (extB ω) B B g).2 = true} =
      ∑ a : ∀ g : Fin 44, Own B B g, #{_p : Fin 309 → Bool | S ⊆ tset B B a} := by
    rw [sum_card_filter fun a (_ : Fin 309 → Bool) => S ⊆ tset B B a]
    refine card_equiv (splitEquiv B B) fun ω => ?_
    simp only [mem_filter, mem_univ, true_and, S, tset, subset_iff, splitEquiv, Equiv.ofBijective_apply, ← tie_split]
    exact ⟨fun h g l => h g l, fun h g l => h (x := ⟨g, by omega⟩) l⟩
  have f : ∑ a : ∀ g : Fin 44, Own B B g, #{_p : Fin 309 → Bool | S ⊆ tset B B a} = #{a | S ⊆ tset B B a} * 2 ^ 309 := by
    rw [card_filter, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [filter_true_of_mem fun _ _ => h, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_mul]
    · rw [filter_false_of_mem fun _ _ => h, card_empty, zero_mul]
  have k := tie_set B B S
  rw [show #S = 4 by decide, card_allOwn] at k
  rw [e, f, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  generalize #{a | S ⊆ tset B B a} = q at k ⊢
  have : q * 2 ^ 309 * 2 ^ 144 ≤ 2 ^ strBits B B := by
    calc _ = q * 2 ^ (36 * 4) * 2 ^ 309 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ k
      _ = _ := by rw [← pow_add, strBits]; congr 1; omega
  exact_mod_cast this

end Glaze.Game.Fixed.Third
