import Pingo.Robust.Proof.Responses.Priced
/-! # The equations on norms hold over the integers -/
noncomputable section
namespace Pingo.Robust.Proof
open Finset Common
namespace Responses

theorem sq_le_of_abs {x B : ℤ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

/-- A half holds 128 coefficients. -/
theorem card_half (h : ℕ) : #{t : Fin (5 * 256) | t.val / 128 = h} ≤ 128 := by
  refine (card_le_card_of_injOn (t := range 128) (fun t : Fin (5 * 256) => t.val % 128) (fun t _ => by simpa using Nat.mod_lt _ (by norm_num))
    fun t ht t' ht' (e : t.val % 128 = t'.val % 128) => Fin.ext ?_).trans_eq (card_range _)
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
  omega

theorem squares_le {y : Vec 5 ℤ} {e : Vec 6 ℤ} (hy : ∀ t, |y t| ≤ 2 ^ 80) (he : ∀ t, |e t| ≤ 2 ^ 77) (h : Fin 11) :
    squares y e h ≤ 2 ^ 167 := by
  unfold squares
  split_ifs
  · refine (sum_le_card_nsmul _ _ _ fun t _ => sq_le_of_abs (hy t)).trans ?_
    have : (#{t : Fin (5 * 256) | t.val / 128 = h.val} : ℤ) ≤ 128 := by exact_mod_cast card_half h
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  · refine (sum_le_card_nsmul _ _ _ fun t _ => sq_le_of_abs (he t)).trans ?_
    rw [card_univ, Fintype.card_fin]; norm_num

theorem cast_squares {R : Type} [CommRing R] (y : Vec 5 ℤ) (e : Vec 6 ℤ) (h : Fin 11) :
    squares (fun t => (y t : R)) (fun t => (e t : R)) h = (squares y e h : ℤ) := by
  unfold squares
  split_ifs <;> push_cast <;> rfl

/-- Two integers in `[0, 2¹⁷⁵)` that agree modulo `P` are equal. -/
theorem eq_of_cast {a b : ℤ} (a0 : 0 ≤ a) (a1 : a < 2 ^ 175) (b0 : 0 ≤ b) (b1 : b < 2 ^ 175) (h : (a : ZMod prime) = b) : a = b := by
  have big : (2 : ℤ) ^ 175 < (prime : ℕ) := by norm_num [prime]
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt a0 (a1.trans big), Int.emod_eq_of_lt b0 (b1.trans big)] at h
  exact h
end Responses
open Responses

theorem norms : Norms := by
  intro x hx y e root hy he hr
  have size : x.2.size ≤ 16 ∧ ∀ h, x.2.at h ≤ 2 ^ 20 := by
    obtain ⟨a, b, -⟩ := total_le hx
    exact ⟨by rcases mem_limits hx with e | e | e <;> simp [e], fun h => by unfold Limits.at; split_ifs <;> assumption⟩
  have short (h) : ∑ j, root h j ^ 2 ≤ 2 ^ 171 := by
    have r (j : Fin 3) : root h j.succ ^ 2 ≤ (2 ^ (11 + 64)) ^ 2 := sq_le_of_abs (by simpa only [Fin.succ_ne_zero, if_false] using hr h j.succ)
    have r0 : root h 0 ^ 2 ≤ (2 ^ (21 + 64)) ^ 2 := sq_le_of_abs (by simpa only [if_true] using hr h 0)
    rw [Fin.sum_univ_succ]
    refine (add_le_add r0 (sum_le_card_nsmul _ _ _ fun j _ => r j)).trans ?_
    rw [card_univ, Fintype.card_fin]; norm_num
  have left (h) : 4 * squares y e h + ∑ j, root h j ^ 2 < 2 ^ 175 := by
    have := squares_le (fun t => (hy t).trans (pow_le_pow_right₀ one_le_two (by omega))) he h
    have := short h
    norm_num at *
    linarith
  refine ⟨left, fun holds h => ?_⟩
  have roots : 0 ≤ ∑ j, root h j ^ 2 := by positivity
  have small : (x.2.at h : ℤ) ≤ 2 ^ 20 := by exact_mod_cast size.2 h
  have : 4 * squares y e h + ∑ j, root h j ^ 2 = 4 * (x.2.at h : ℤ) ^ 2 + 1 := by
    refine eq_of_cast (by linarith [squares_nonneg y e h]) (left h) (by positivity) ?_ ?_
    · have := pow_le_pow_left₀ (by positivity) small 2
      norm_num at this ⊢
      linarith
    · have := holds h
      rw [cast_squares] at this
      push_cast
      exact this
  omega

end Pingo.Robust.Proof
