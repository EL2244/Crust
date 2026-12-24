import Mathlib
/-! # Means, uniform draws and indicators

The games that import this file write a probability as a nested mean: each random choice is one `Ex`, and the event is an
indicator. Values lie in `ℝ≥0∞`, so that no sum needs a proof of convergence. -/
open scoped ENNReal BigOperators Classical
namespace Shared.QueryTrees

/-- The probability of the event `S` under the distribution `μ`. -/
noncomputable abbrev Pr {α : Type} (μ : PMF α) (S : Set α) : ℝ≥0∞ := μ.toOuterMeasure S
/-- The mean of `f` under the distribution `μ`. -/
noncomputable def Ex {α : Type} (μ : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, μ x * f x
/-- The uniform distribution on a finite type. On a type of functions it is a random oracle, drawn whole. -/
noncomputable def unif (X : Type) [Fintype X] [Nonempty X] : PMF X := PMF.uniformOfFintype X
/-- The indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0
/-- The absolute difference of two probabilities. -/
noncomputable def absDiff (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) ⊔ (b - a)

theorem pi_fin_sum {α : Type} : ∀ (n : ℕ) (p : Fin n → PMF α), ∑' x : Fin n → α, ∏ i, p i (x i) = 1
  | 0, p => by simp
  | n + 1, p => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq, ENNReal.tsum_prod']
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [ENNReal.tsum_mul_left, pi_fin_sum n fun i => p i.succ, mul_one]
      exact (p 0).tsum_coe

theorem pi_sum {ι α : Type} [Fintype ι] (p : ι → PMF α) : ∑' x : ι → α, ∏ i, p i (x i) = 1 := by
  let e := (Fintype.equivFin ι).symm
  rw [← pi_fin_sum _ fun i => p (e i), ← (Equiv.arrowCongr e (Equiv.refl α)).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← e.prod_comp]; simp [Equiv.arrowCongr_apply]

/-- Independent draws, one from `p i` for each index `i`. -/
noncomputable def indep {ι α : Type} [Fintype ι] (p : ι → PMF α) : PMF (ι → α) :=
  ⟨fun x => ∏ i, p i (x i), pi_sum p ▸ ENNReal.summable.hasSum⟩

/-- The distribution with mass in proportion to a weight, or a point mass if the weights have no finite nonzero sum. -/
noncomputable def weighted {X : Type} [Inhabited X] (wt : X → ℝ≥0∞) : PMF X :=
  if h : (∑' x, wt x) ≠ 0 ∧ (∑' x, wt x) ≠ ⊤ then PMF.normalize wt h.1 h.2 else PMF.pure default

end Shared.QueryTrees
