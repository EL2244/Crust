import RimeCapped.Statement.Row
import Common.Tools.ChallengeMoment
import Common.Tools.ChallengePsd
/-! # The peak from 128 roots, and the tail at one root -/
noncomputable section
namespace RimeCapped.Levers.Share
open Classical Finset Function Real Common Common.Challenge
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Challenge.ball

theorem zeta_rev (j : Fin 256) : zeta j.rev = (starRingEnd ℂ) (zeta j) := by
  have e : 511 * (2 * j.val + 1) = 2 * j.rev.val + 1 + 512 * (2 * j.val) := by rw [Fin.val_rev]; omega
  rw [zeta, zeta, map_pow, conj_om, ← pow_mul, e, pow_add om _ (512 * _), pow_mul om 512, om_pow_512, one_pow, mul_one]
theorem spec_rev (c : RimeCapped.Challenge) (j : Fin 256) : spec c (zeta j.rev) = spec c (zeta j) := by
  have : evalAt c (zeta j.rev) = (starRingEnd ℂ) (evalAt c (zeta j)) := by simp [evalAt, zeta_rev, map_sum]
  rw [spec, this, Complex.norm_conj, spec]
/-- A bound at the first 128 roots is a bound on the stretch. -/
theorem peak_of_spec {c : RimeCapped.Challenge} {P : ℝ} (h : ∀ j : Fin 256, j.val < 128 → spec c (zeta j) ≤ P) : Peak P c := fun v => by
  have all (j : Fin 256) : spec c (zeta j) ≤ P := by
    by_cases l : j.val < 128
    · exact h j l
    · rw [← spec_rev]; exact h _ (by rw [Fin.val_rev]; omega)
  have flat (u : Vec 1 ℝ) : energy u = ∑ e : Fin 256, u (finProdFinEquiv ((0 : Fin 1), e)) ^ 2 := by
    rw [energy, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [flat, flat]
  simp only [scale_emb]
  set x : Fin 256 → ℝ := fun e => v (finProdFinEquiv ((0 : Fin 1), e))
  have a := parseval (conv c x)
  have b := parseval x
  simp_rw [ev_conv, norm_mul, mul_pow] at a
  have : ∑ j, ‖evalAt c (zeta j)‖ ^ 2 * ‖ev x j‖ ^ 2 ≤ ∑ j, P * ‖ev x j‖ ^ 2 :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (all j) (sq_nonneg _)
  rw [← mul_sum, a, b] at this
  linarith
/-- The tail at one root, from the exponential moment. -/
theorem few_high {w : ℕ} (hw : w ≤ 256) {x P : ℝ} (h0 : 0 ≤ x) (hx : w * x < 1) (j : Fin 256) :
    (#{c ∈ ball w | P < spec c (zeta j)} : ℝ) ≤ #(ball w) * (exp (-(x * P)) / (1 - w * x)) := by
  have m := mgf_ball w hw (zeta j) (zeta_pow_256 j) x h0 hx
  have N : (0 : ℝ) < #(ball w) := by exact_mod_cast card_pos.2 (ball_nonempty hw)
  have l : #{c ∈ ball w | P < spec c (zeta j)} * exp (x * P) ≤ ∑ c ∈ ball w, exp (x * spec c (zeta j)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun c hc => exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hc).2.le h0)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le)
  rw [div_le_iff₀ N] at m
  rw [exp_neg, ← le_div_iff₀ (exp_pos _)] at *
  refine l.trans ((div_le_div_of_nonneg_right m (exp_pos _).le).trans_eq ?_)
  ring
/-- Few challenges pass the bound P at some root. -/
theorem few_peaks {w : ℕ} (hw : w ≤ 256) {x P : ℝ} (h0 : 0 ≤ x) (hx : w * x < 1) :
    (#{c ∈ ball w | ¬ Peak P c} : ℝ) ≤ 128 * (#(ball w) * (exp (-(x * P)) / (1 - w * x))) := by
  have sub : {c ∈ ball w | ¬ Peak P c} ⊆ ({j : Fin 256 | j.val < 128} : Finset _).biUnion fun j => {c ∈ ball w | P < spec c (zeta j)} := fun c hc => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hc
    by_contra n
    exact h2 (peak_of_spec fun j l => not_lt.1 fun e => n (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, l⟩, mem_filter.2 ⟨h1, e⟩⟩))
  refine (Nat.cast_le.2 ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun j _ => few_high hw h0 hx j).trans_eq ?_
  rw [Fin.card_filter_val_lt, nsmul_eq_mul]; norm_num
end RimeCapped.Levers.Share
