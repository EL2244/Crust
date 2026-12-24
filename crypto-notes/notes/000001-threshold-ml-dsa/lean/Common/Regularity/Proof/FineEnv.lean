import Common.Regularity.Proof.Plan
import Common.Regularity.Proof.NumEnv

/-! # The finer envelope bounds the character sums of the pieces of a cell

The finer envelope differs from the first one only for frequencies of size 11 to 16,384. There the sine of the angle is
near the angle, and the failing values count by their number. -/

noncomputable section
namespace Common.Regularity
open Classical Finset Real _root_.Common.Regularity.Num
namespace Fine

theorem sin_ang_mid {n : ℕ} (hn : n ≤ 16384) : 3.1415 * n / 8380417 ≤ sin (ang n) := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have n1 : (n : ℝ) ≤ 16384 := by exact_mod_cast hn
  have lo : 3.141592 * n / 8380417 ≤ ang n := by unfold ang; gcongr; exact pi_gt_d6.le
  have hi : ang n ≤ 0.01 := by
    refine le_trans (show ang n ≤ 4 * 16384 / 8380417 by unfold ang; gcongr; exact pi_le_four) (by norm_num)
  have a0 := ang_nonneg n
  have cube : ang n ^ 3 ≤ 0.0001 * ang n := by nlinarith [mul_le_mul hi hi a0 (by norm_num)]
  have := sin_ge_sub_cube a0
  linarith

theorem phiF_le (n : ℕ) : 0 ≤ phiF n ∧ phiF n ≤ phiW n := by
  unfold phiF
  split_ifs with h10 h
  · have := phiW_range n
    rw [phiW, if_pos h10] at this ⊢
    exact ⟨this.1, le_rfl⟩
  · have n11 : (11 : ℝ) ≤ n := by exact_mod_cast (show 11 ≤ n by omega)
    have n1 : (n : ℝ) ≤ 16384 := by exact_mod_cast h
    refine ⟨by positivity, ?_⟩
    rw [phiW, if_neg h10]
    split_ifs with h35
    · have : (10.19 : ℝ) / n ≤ 10.19 / 11 := by gcongr
      norm_num at this ⊢
      linarith
    · rw [div_add' _ _ _ (by positivity)]
      gcongr
      linarith
  · rw [phiW, if_neg h10, if_neg (by omega)]
    exact ⟨by positivity, le_rfl⟩

end Fine
open Fine

theorem envF : EnvF := by
  intro a b C n₁ n₂ hC hsum h x
  have old := envW a b C n₁ n₂ hC hsum h x
  have hs : C ≤ q := by simp only [q]; omega
  have h1 := norm_hat_span_mul_le b (w := n₁) (by simp only [q]; omega) x
  have h2 := norm_hat_span_mul_le (b + n₁) (w := n₂) (by simp only [q]; omega) x
  have hR := norm_hat_rest hs (by omega) h x
  have C0 : (523776 : ℝ) ≤ C := by exact_mod_cast (show 523776 ≤ C by omega)
  have C1 : (C : ℝ) ≤ 523777 := by exact_mod_cast (show C ≤ 523777 by omega)
  have P1 := norm_nonneg (hat (span b n₁) x)
  have P2 := norm_nonneg (hat (span (b + n₁) n₂) x)
  rw [psiW, phiW] at old
  rw [psiF, phiF]
  generalize x.valMinAbs.natAbs = n at *
  generalize ‖hat (span b n₁) x‖ = P at *
  generalize ‖hat (span (b + n₁) n₂) x‖ = P' at *
  generalize ‖hat (span a C \ span b 523383) x‖ = R at *
  split_ifs with h10 hm
  · rwa [if_pos h10] at old
  · have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have low : (P + P') * (3.1415 * n / 8380417) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (sin_ang_mid hm) (add_nonneg P1 P2)).trans (by linarith)
    have key : P + P' ≤ C * (10.19 / n) := by
      rw [mul_div_assoc', le_div_iff₀ n0]
      nlinarith
    push_cast at hR
    nlinarith
  · rwa [if_neg h10, if_neg (by omega)] at old

theorem shapeF : ShapeF :=
  ⟨⟨by simp [psiF, phiF], fun _ => ⟨(phiF_le _).1, (phiF_le _).2.trans (phiW_range _).2⟩⟩, fun _ => (phiF_le _).2⟩

theorem Fine.bound_le {ψ χ χ' : Fq → ℝ} (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, 0 ≤ χ x) (h : ∀ x, χ x ≤ χ' x) (A : Mat) :
    0 ≤ bound ψ χ A ∧ bound ψ χ A ≤ bound ψ χ' A :=
  ⟨sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => h1 _) (prod_nonneg fun _ _ => h0 _),
    sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => h1 _) fun _ _ => h _)
      (prod_nonneg fun _ _ => h0 _)⟩

theorem fineLe : FineLe := fun A =>
  bound_le (fun x => (shapes.1.2 x).1) (fun x => (shapeF.1.2 x).1) shapeF.2 A

end Common.Regularity
