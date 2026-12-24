import AllLive.Witness.SharpRow
import MomentMatching.Witness.Near
/-! # The floor on the slope at the stock row for 3 of 5 -/
namespace AllLive.Witness
open Finset MeasureTheory MomentMatching
open scoped Nat
set_option exponentiation.threshold 500

theorem Rhat_sq_le {i : ℕ} (hi : i < 269) : Rhat stock3of5.B rule0.ψ (i + 1) ^ 2 ≤ (squares0.getD i 0 : ℕ) / 2 ^ 200 := by
  refine le_trans (le_of_eq ?_) (coef_sq_le hi)
  have e : ∫ t, h (i + 1) (t + stock3of5.B) * rule0.ψ t ∂γ1 = moment stock3of5 (i + 1) / √((i + 1)! : ℝ) := by
    rw [moment, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show h _ _ * stock3of5.W t = _
    rw [h]; ring
  rw [coefH_δf plain0, if_neg i.succ_ne_zero, MomentMatching.Proof.Near.Rhat_eq, e, div_div, mul_comm]
  rfl

theorem sum_getD : ∀ (n : ℕ) (l : List ℕ), ∑ i ∈ range n, l.getD i 0 = (l.take n).sum
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | n + 1, a :: l => by
    rw [sum_range_succ', List.take_succ_cons, List.sum_cons, ← sum_getD n l, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

set_option maxHeartbeats 4000000 in
theorem low_squares : (squares0.take 10).sum ≤ 2 ^ 112 ∧ (squares0.take 18).sum ≤ 2 ^ 142 := by decide +kernel
attribute [local irreducible] squares0

theorem miss_le {j n e : ℕ} (hn : 2 * j - 2 = n) (h269 : n ≤ 269) (he : e ≤ 100) (h : (squares0.take n).sum ≤ 2 ^ (200 - 2 * e)) :
    miss j stock3of5.B rule0.ψ ≤ 1 / 2 ^ e := by
  rw [miss, hn, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have a : ∑ k ∈ Icc 1 n, Rhat stock3of5.B rule0.ψ k ^ 2 = ∑ i ∈ range n, Rhat stock3of5.B rule0.ψ (i + 1) ^ 2 := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_right, add_comm 1]
  have b : ((∑ i ∈ range n, squares0.getD i 0 : ℕ) : ℝ) ≤ 2 ^ (200 - 2 * e) := by rw [sum_getD]; exact_mod_cast h
  rw [a]
  calc _ ≤ ∑ i ∈ range n, ((squares0.getD i 0 : ℕ) : ℝ) / 2 ^ 200 :=
        sum_le_sum fun i hi => Rhat_sq_le ((mem_range.1 hi).trans_le h269)
    _ ≤ 2 ^ (200 - 2 * e) / 2 ^ 200 := by rw [← sum_div, ← Nat.cast_sum]; gcongr
    _ = _ := by
        rw [show (2 : ℝ) ^ 200 = 2 ^ (200 - 2 * e) * (2 ^ e) ^ 2 by rw [← pow_mul, ← pow_add]; congr 1; omega]
        field_simp

/-- The table of the row leaves its first ten coefficients a length of at most `2^-44` and its first eighteen at most `2^-29`. At a
root of `He_10` the left side of `NearSlope` is at least 1.41, and the table's own `M` is at most 1.62. -/
theorem floor_met : 0 < pr rule0.ψ ∧ miss 6 stock3of5.B rule0.ψ ≤ 1 / 2 ^ 44 ∧ miss 10 stock3of5.B rule0.ψ ≤ 1 / 2 ^ 29 ∧
    (∃ x, He 10 x = 0 ∧ 1.41 ≤ (1 - 3 ^ 10 / 2 * miss 10 stock3of5.B rule0.ψ) *
      Real.exp (x * stock3of5.B - bend 10 x stock3of5.B * stock3of5.B ^ 2)) ∧ 1 / pr rule0.ψ ≤ 1.62 := by
  have p : 0.621112144 ≤ pr rule0.ψ := rateNear.1
  have m := miss_le (j := 10) (e := 29) rfl (by norm_num) (by norm_num) low_squares.2
  refine ⟨by linarith, miss_le (e := 44) rfl (by norm_num) (by norm_num) low_squares.1, m, ?_,
    by rw [div_le_iff₀ (by linarith)]; linarith⟩
  obtain ⟨x, a, b, e⟩ := MomentMatching.Witness.root_ten
  refine ⟨x, e, ?_⟩
  have hB : stock3of5.B = 0.0715 := by norm_num [Row.B, stock3of5]
  generalize miss 10 stock3of5.B rule0.ψ = ε at m ⊢
  rw [hB]
  have k : bend 10 x 0.0715 ≤ 0.11 :=
    (MomentMatching.Witness.bend_le (by linarith) (by norm_num) b le_rfl (by norm_num)).trans (by norm_num)
  have s : 1.413 ≤ Real.exp (x * 0.0715 - bend 10 x 0.0715 * 0.0715 ^ 2) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 0.3468 ≤ _ by linarith))
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]
  have t : (0.9999 : ℝ) ≤ 1 - 3 ^ 10 / 2 * ε := by linarith
  exact le_trans (by norm_num) (mul_le_mul t s (by norm_num) (by linarith))

end AllLive.Witness
