import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpFitSum
import Graupel.Statement.Reductions.Verdict
open Common
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function
open Graupel.Proof.Sign (Engine)
variable {E : Engine} {S : Setup E}

theorem weigh_small {x y : S.R} {b : ℝ} (h : Within (S.coef x) 0 (b / realQ)) (b0 : 0 ≤ b) {ρ : Vec 60 ℤ}
    (r : ∀ i, -128 ≤ ρ i ∧ ρ i < 128) (u : y = x) : ∃ c : ℤ, (c : ZQ) = weigh S ρ y ∧ |(c : ℝ)| ≤ 128 * √15360 * b := by
  subst u
  obtain ⟨e, he, a⟩ := h
  have Q0 : 0 < realQ := by norm_num [realQ]
  have int (i) : ∃ z : ℤ, (z : ZQ) = S.coef y i ∧ (z : ℝ) = realQ * e i := by
    obtain ⟨z, hz⟩ := (a i).differ (aims_val _)
    refine ⟨(S.coef y i).val + Q * z, by
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val], ?_⟩
    rw [Pi.zero_apply, zero_add] at hz
    rw [hz, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← q6]; field_simp
  choose z hz hz' using int
  refine ⟨∑ i, ρ i * z i, by simp [weigh, Fintype.linearCombination_apply, hz, mul_comm], abs_le_of_sq_le_sq ?_ (by positivity)⟩
  have one : ∑ i, (ρ i : ℝ) ^ 2 ≤ 128 ^ 2 * 15360 := (sum_le_card_nsmul _ _ (128 ^ 2) fun i _ => by
    have := r i; exact sq_le_sq' (by exact_mod_cast this.1) (by exact_mod_cast this.2.le)).trans (by simp; norm_num)
  have two : ∑ i, (z i : ℝ) ^ 2 ≤ b ^ 2 := by
    simp only [hz', mul_pow, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by field_simp)
  push_cast
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ((mul_le_mul one two (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
end Graupel.Proof.Up.Held
