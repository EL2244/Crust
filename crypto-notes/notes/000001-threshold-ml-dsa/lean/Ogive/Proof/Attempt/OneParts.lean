import Ogive.Proof.Plan.AttemptForms
import Ogive.Proof.Attempt.Dither
import RimeCapped.Proof.Basics
/-! # Lemma 4: products over the hidden groups -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec eps onCoset RealPair ix)
open AllLive (wt shift Filter)
open RimeCapped (coin sure)
variable {ρ : Row} {A : Mat} {c : Challenge} {h : ℕ}

theorem onGrid_of_exact (hV : 0 < ρ.V) {y : Pair} (hy : ρ.exactNonce A y ≠ 0) : ρ.OnGrid (image A y) := by
  obtain ⟨p₁, p₂⟩ := Rime.Constants.width_pos (h := 1) one_pos hV
  have z : image A 0 = 0 := by funext i; simp [Common.image, Mat.app, ringMul, modq]
  refine given_passes (test := fun y => ρ.OnGrid (image A y)) (event_ne_zero_iff.2 ⟨0, ?_, Rime.Constants.gaussAt_ne_zero p₁ p₂ 0 0⟩) hy
  exact .inr fun p => by rw [z]; exact ⟨by simp, by simp [q]⟩
theorem ind_all {ι : Type} [Fintype ι] (E : ι → Prop) : ind (∀ i, E i) = ∏ i, ind (E i) := by
  by_cases a : ∀ i, E i
  · rw [ind_pos a, prod_eq_one fun i _ => ind_pos (a i)]
  · obtain ⟨i, hi⟩ := not_forall.1 a
    rw [ind_neg a, prod_eq_zero (mem_univ i) (ind_neg hi)]
theorem unif_values (v : Fin h → ρ.Value) : unif (Fin h → ρ.Value) v = (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ ^ h := by
  rw [unif_pi, each_apply]; simp only [unif_apply, prod_const, card_univ, Fintype.card_fin]
/-- Values and counts of several groups are nearly uniform values and independent normal counts. -/
theorem joint_le {K : ℝ≥0∞} (X : Fin h → Pair) (v : Fin h → ρ.Value)
    (J : ∀ g n, mean (ρ.exactNonce A) (fun y => ind (ρ.value (image A y) = v g) * ρ.exactCount y c (X g) n) ≤ K * ρ.single n)
    (F : (Fin h → ℤ) → ℝ≥0∞) :
    mean (each h fun _ => ρ.exactNonce A) (fun y => ind ((fun g => ρ.value (image A (y g))) = v) *
      mean (each h fun g => ρ.exactCount (y g) c (X g)) F) ≤ K ^ h * mean (each h fun _ => ρ.single) F := by
  calc _ = ∑' n, (∏ g, mean (ρ.exactNonce A) fun y => ind (ρ.value (image A y) = v g) * ρ.exactCount y c (X g) (n g)) * F n := by
        simp only [← Gauss.mean_each_prod, ← mean_mul_const]
        unfold mean
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => ?_
        simp only [← ENNReal.tsum_mul_left, funext_iff, ind_all, prod_mul_distrib, each_apply, mul_assoc]
    _ ≤ ∑' n, (∏ g : Fin h, K * ρ.single (n g)) * F n := ENNReal.tsum_le_tsum fun n => mul_le_mul_left (prod_le_prod' fun g _ => J g (n g)) _
    _ = _ := by
        unfold mean
        simp only [← ENNReal.tsum_mul_left, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, each_apply, mul_assoc]
theorem Row.ϱ_rpow_div (ρ : Row) (x : ℝ) : ρ.ϱ ^ (x / ρ.u₁) = exp (-x) := by
  rw [Row.ϱ, ← exp_mul]; congr 1; have := ρ.u₁_pos; field_simp
/-- The mean of ϱ to the count of a group is e^(θ - Λ/3). -/
theorem mean_count (D : DitherMean) {X : Pair} (short : wt (shift c X) (shift c X) / (288 * ρ.V) ≤ ρ.B ^ 2) (y : Pair) :
    mean (ρ.exactCount y c X) (fun n => .ofReal (ρ.ϱ ^ n)) = .ofReal (exp (-(ρ.Λ / 3))) *
      .ofReal (exp (-(wt y (shift c X) / (96 * ρ.V) + wt (shift c X) (shift c X) / (576 * ρ.V)))) := by
  rw [Row.exactCount, D, Row.ϱ_rpow_div, div_mul_cancel₀ _ ρ.u₁_pos.ne', sq_sqrt (sub_nonneg.2 short), ← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; ring
theorem zpow_sum' {a : ℝ} (ha : a ≠ 0) {ι : Type} (s : Finset ι) (n : ι → ℤ) : a ^ ∑ i ∈ s, n i = ∏ i ∈ s, a ^ n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ ha, ih]
/-- The mean of ϱ to the total count. -/
theorem mean_total (p : Fin h → PMF ℤ) {a : ℝ} (a0 : 0 ≤ a) (n' : ℤ) :
    mean (each h p) (fun n => .ofReal (a * ρ.ϱ ^ (n' + ∑ g, n g))) =
      .ofReal (a * ρ.ϱ ^ n') * ∏ g, mean (p g) fun n => .ofReal (ρ.ϱ ^ n) := by
  have r := ρ.ϱ_pos
  rw [← Gauss.mean_each_prod, ← mean_mul]
  refine mean_congr _ fun n _ => ?_
  rw [zpow_add₀ r.ne', zpow_sum' r.ne', ← mul_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (zpow_pos r _).le]
end Ogive
