import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Pingo.Statement.Base.Family
-- A copy of `Pingo.Rate.Proof.Union`, cut to what is used here.
/-! # The union over all rests, and a smoothing bound -/
noncomputable section
namespace Pingo.Rate
open Classical Finset Real Common Coin Squares
open scoped ENNReal

/-- If each rest fails with a chance of at most `ε`, a deal passes with a chance of at least `1 - n ε`. -/
theorem union {ρ : Row} {X : Type} (P : PMF ((X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair)) {ε : ℝ} (h0 : 0 ≤ ε)
    {good : Part → Prop} (h : ∀ A i, #A = ρ.active → i ∈ A → mean P (fun d => ind ¬good (d.1.2 i A)) ≤ .ofReal ε) :
    1 - ρ.N.choose ρ.active * ρ.active * ε ≤
      (P.toOuterMeasure {d | ∀ A : Finset (Fin ρ.N), #A = ρ.active → ∀ i ∈ A, good (d.1.2 i A)}).toReal := by
  set E := fun d : (X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair => ∀ A : Finset (Fin ρ.N), #A = ρ.active → ∀ i ∈ A, good (d.1.2 i A)
  have bad : mean P (fun d => ind ¬E d) ≤ .ofReal (ρ.N.choose ρ.active * ρ.active * ε) := by
    calc mean P (fun d => ind ¬E d)
        ≤ mean P fun d => ∑ A ∈ powersetCard ρ.active univ, ∑ i ∈ A, ind ¬good (d.1.2 i A) := mean_mono _ fun d _ => by
          refine le_trans (ind_mono fun n => ?_) ((ind_exists_mem_le _ fun A => ∃ i ∈ A, ¬good (d.1.2 i A)).trans
            (sum_le_sum fun A _ => ind_exists_mem_le _ _))
          simp only [E, not_forall] at n
          obtain ⟨A, hA, i, hi, n⟩ := n
          exact ⟨A, mem_powersetCard.2 ⟨subset_univ _, hA⟩, i, hi, n⟩
      _ ≤ ∑ A ∈ powersetCard ρ.active (univ : Finset (Fin ρ.N)), (ρ.active : ℝ≥0∞) * .ofReal ε := by
          rw [mean_sum]
          refine sum_le_sum fun A hA => ?_
          have hA := (mem_powersetCard.1 hA).2
          rw [mean_sum]
          exact (sum_le_card_nsmul _ _ _ fun i hi => h A i hA hi).trans_eq (by rw [hA, nsmul_eq_mul])
      _ = _ := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have one : mean P (fun d => ind (E d)) + mean P (fun d => ind ¬E d) = 1 := by
    rw [← mean_add]; simp only [ind_add_ind_not, mean_const]
  have := congrArg ENNReal.toReal one
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_ind] at this
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) bad
  simp only [ENNReal.toReal_one] at *
  linarith

theorem smooth {n : ℕ} (h : n ≤ 2 ^ 40) : ENNReal.ofReal (1 + Gauss.delta 3) ^ n ≤ .ofReal (1000001 / 1000000) := by
  have d0 := Gauss.delta_nonneg 3
  have d1 : Gauss.delta 3 ≤ 1 / 2 ^ 100 := Gauss.delta_three_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show (-255.2 : ℝ) ≤ -(100 : ℕ) by norm_num)).trans_eq (by rw [rpow_neg zero_le_two, rpow_natCast, one_div]))
  have n1 : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast h
  have x1 : n * Gauss.delta 3 ≤ 1 / 2 ^ 60 := (mul_le_mul n1 d1 d0 (by positivity)).trans_eq (by norm_num)
  rw [← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) (show _ ≤ exp (Gauss.delta 3) by linarith [add_one_le_exp (Gauss.delta 3)]) n).trans ?_)
  rw [← exp_nat_mul]
  refine (exp_le_exp.2 x1).trans ((exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num))

end Pingo.Rate
