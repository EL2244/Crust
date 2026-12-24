import Ml87.Pingo.Statement.Base.Family
import Ml87.Pingo.Proof.Base.Relation.Main
import Ml87.Pingo.Proof.Base.Scores.Attempt
import Ml87.Pingo.Proof.Base.Scores.Ends
-- A copy of `Pingo.Scores.Proof.Meets`, cut to what is used here.
/-! # Attempts as independent signers, bounds on sums of provable scores, and the mass of the tilt -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory Finset Classical JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Common
open scoped ENNReal

theorem indep_map {ι α β : Type} [Fintype ι] (p : ι → PMF α) (f : α → β) :
    indep (fun i => (p i).map f) = (indep p).map fun a i => f (a i) := by
  ext b
  simp only [indep_apply, PMF.map_apply]
  rw [← tsum_pi_prod]
  refine tsum_congr fun a => ?_
  split_ifs with h
  · exact prod_congr rfl fun i _ => if_pos (congrFun h i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

section
variable {d m : ℕ} {H W : Type} [Fintype H] [Finite W] {I : Images d W} {η B : ℝ} {P : H → Glaze.Party d m}
  {μ : H → Measure (Glaze.Vec (m + 1))} [∀ i, IsProbabilityMeasure (μ i)]

theorem attempt_fixed (h1 : η < 1) (h : AllHonest I η B P fun _ i => (P i).chal) : attempt I P (fun _ i => (P i).chal) μ =
    (indep fun i => signer I (P i) (μ i)).map fun x => (fun i => (x i).1, fun i => (x i).2) := by
  ext ⟨y, n⟩
  rw [attempt_apply h1 h]
  exact ((map_equiv_apply (Equiv.arrowProdEquivProdArrow H (fun _ => Fin d → ℤ) fun _ => ℤ) _ (y, n)).trans (indep_apply _ _)).symm

end

theorem evenMass_eq (A : Mat) (w : Vec 8 Fq) : evenMass (images A) w = inside w := by
  rw [inside_eq A (good_nonempty A), PMF.uniformOfFinset_apply, evenMass]

variable {Γ : Family} {C : Finset (Party Γ)} {A : Team Γ} {e : Party Γ → Option Early} {ω : Party Γ → Γ.tw.W} {c : Challenge}

theorem provable_finite (j : Party Γ) : (provable e ω c j).Finite := by
  unfold provable; split_ifs
  exacts [Set.finite_empty, (Relation.confined _ _ _ _ _).1]

theorem between {n : Party Γ → ℤ} (h : ∀ j ∈ A.1 ∩ C, n j ∈ provable e ω c j) :
    bottom C A e ω c ≤ ∑ j ∈ A.1 ∩ C, n j ∧ ∑ j ∈ A.1 ∩ C, n j ≤ top C A e ω c :=
  ⟨sum_le_sum fun j hj => csInf_le (provable_finite j).bddBelow (h j hj),
    sum_le_sum fun j hj => le_csSup (provable_finite j).bddAbove (h j hj)⟩

theorem tsum_tilt : tsum (tilt C A e c) = 1 + mean (unif (Party Γ → Γ.tw.W)) fun ω => ∑' v, lackAt C A e ω c v := by
  rw [ENNReal.tsum_prod', ← mean_const (unif (Party Γ → Γ.tw.W)) 1, ← mean_add, mean]
  exact tsum_congr fun ω => by simp only [tilt, ENNReal.tsum_mul_left, ENNReal.tsum_add, PMF.tsum_coe]

theorem cut_ge : 1 ≤ cutFactor * (1 + 2⁻¹ ^ 110) := bounded_nonneg (μ := latent' 257 (.refl _ _) 0) (latentFloor.2 _ _)
theorem smooth_ge : 1 ≤ smoothFactor (1 / 2 ^ 110) := by rw [smoothFactor, one_le_div (by norm_num)]; norm_num

end Pingo.Scores.Proof
