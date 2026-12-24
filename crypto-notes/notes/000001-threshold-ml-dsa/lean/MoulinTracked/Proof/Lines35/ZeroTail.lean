import MoulinTracked.Proof.Lines35.ZeroLow
import MoulinTracked.Proof.Lines35.ZeroTailGen
import MoulinTracked.Proof.Lines35.ZeroX
import MoulinTracked.Proof.Signs.MhE3

open MeasureTheory Finset
open scoped Classical Nat

namespace MoulinTracked.Proof.Lines35.Zero

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma c_wt : ∀ t < 3, ∀ x < 89, weight t (4 + x) = wt t x := by decide +kernel

lemma typ (a : Fin H) : Typ lines a (lineType a) where
  lt := by rw [type_eq]; exact Nat.lt_succ_of_le (PRO_kind a)
  low := rfl
  h := rfl
  σ := rfl
  w x := by
    show (if (4 + x.val) < 4 then (1 : ℤ) else weight (lineType a) (4 + x.val)) = _
    rw [if_neg (by omega)]
    exact c_wt _ (by rw [type_eq]; exact Nat.lt_succ_of_le (PRO_kind a)) x x.2

lemma ind_zero {K : ℕ} (hK : K = 2 ∨ Odd K) : ∫ y, wick (projK ind rho K) y ^ 2 ∂(γ (Fin H)) = 0 := by
  have z : ∀ A, projK ((lines.psrc V rho).S A) rho K = 0 := fun A => by
    rw [lines_eq]; exact low_deg_zero rho_pos.ne' hK V A V_flat.orth
  have w0 : ∀ u : Fin H → ℝ, wick (0 : MP (Fin H)) u = 0 := fun u => by
    have := (wickS0 (Fin H)).smul 0 0 u
    rwa [zero_smul, zero_mul] at this
  have e := two_columns lines V rho K 0
  simp only [sub_zero] at e
  have e0 : ∑ A, (lines.psrc V rho).u A * ∫ y, wick (projK ((lines.psrc V rho).S A) rho K) y ^ 2 ∂(γ (Fin H)) = 0 :=
    sum_eq_zero fun A _ => by rw [z A]; simp only [w0]; rw [zero_pow two_ne_zero, integral_zero, mul_zero]
  have p1 : 0 ≤ ∑ A, (lines.psrc V rho).u A *
      ∫ y, wick (projK ((lines.psrc V rho).S A) rho K - projK ind rho K) y ^ 2 ∂(γ (Fin H)) :=
    sum_nonneg fun A _ => mul_nonneg ((lines.psrc V rho).u_nonneg A) (integral_nonneg fun _ => sq_nonneg _)
  have p2 : 0 ≤ ∫ y, wick (projK ind rho K) y ^ 2 ∂(γ (Fin H)) := integral_nonneg fun _ => sq_nonneg _
  linarith

def tailQ (X : ℚ) : ℚ := (17 + 1) * (∑ r ∈ Icc 1 17, ((675840 : ℕ).descFactorial r / r ! *
  (r * (53‼ : ℕ) * ((r : ℚ) / 675840) ^ 27)) * ((675840 : ℕ).descFactorial r / r ! * X ^ r) +
  2 * (675840 * X) ^ (17 + 1) / (17 + 1)!)

lemma c_tail : tailQ (980 / 2 ^ 40) < (1 / 2 ^ 118) ^ 2 := by decide +kernel

lemma tail_eq : tailB (Fintype.card (Fin H)) 17 (980 / 2 ^ 40) = (tailQ (980 / 2 ^ 40) : ℝ) := by
  have e : ∀ r, (((675840 : ℕ).choose r : ℕ) : ℝ) = ((675840 : ℕ).descFactorial r : ℝ) / r ! := fun r => by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [card_H]
  simp only [tailB, tailQ, e]
  push_cast
  rfl

theorem above_52 : NormLt (fun _ => above52) 2 (1 / 2 ^ 118) := by
  have e : ∀ y, above52 y = ind.F rho y - ∑ K ∈ insert 0 (evens 4 52), wick (projK ind rho K) y := fun y => by
    rw [sum_insert (by decide), wick_projK_zero, above52, F0_eq, base52,
      sum_congr rfl fun K hK => (zero_deg (by have := (mem_Icc.1 (mem_filter.1 hK).1).1; omega) y).symm]
    ring
  unfold NormLt moment
  rw [← sum_mul, law.sum_u, one_mul]
  simp only [e]
  rw [rem_tail ind rho_pos rho_lt]
  refine lt_of_le_of_lt (tsum_out_le (B := (tailQ (980 / 2 ^ 40) : ℝ)) (fun K => ∫ y, wick (projK ind rho K) y ^ 2 ∂(γ (Fin H))) _ _
    (fun K => integral_nonneg fun _ => sq_nonneg _) (fun K _ => le_rfl) fun s hs => ?_) ((rcl c_tail).trans_eq (Rat.cast_pow _ _))
  rw [← tail_eq, ← sum_filter_add_sum_filter_not s (fun K => 54 ≤ K), sum_eq_zero (s := s.filter fun K => ¬ 54 ≤ K)
    fun K hK => ind_zero ?_, add_zero]
  · exact degs_le lines rho V_flat rho_pos.ne' (fun a n => line_X (typ a) rho_sq n) (by norm_num)
      (by rw [card_H]; norm_num) 17 _ fun K hK => (mem_filter.1 hK).2
  · obtain ⟨h1, h2⟩ := mem_filter.1 hK
    have h3 := hs K h1
    simp only [mem_insert, evens, mem_filter, mem_Icc, not_or, not_and] at h3
    rcases Nat.even_or_odd K with he | ho
    · left
      obtain ⟨j, hj⟩ := he
      by_contra hne
      exact h3.2 ⟨by omega, by omega⟩ ⟨j, hj⟩
    · exact Or.inr ho

end MoulinTracked.Proof.Lines35.Zero
