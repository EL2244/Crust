import LowerBounds.Trapdoor.Statement
/-! # Means under a distribution

Facts on the mean of a function with values in `[0, ∞]` under a distribution: how it passes through `bind`, `map`
and sums, and that under independent draws the mean of a product is the product of the means. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal

variable {α β ι : Type}

/-- The mean of `F` under `p`. -/
def ex (p : PMF α) (F : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * F x

theorem ex_bind (p : PMF α) (q : α → PMF β) (F : β → ℝ≥0∞) :
    ex (p.bind q) F = ex p fun a => ex (q a) F := by
  simp only [ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem ex_pure (a : α) (F : α → ℝ≥0∞) : ex (PMF.pure a) F = F a := by
  simp only [ex, PMF.pure_apply]
  rw [tsum_eq_single a (fun b hb => by simp [hb])]
  simp

theorem ex_map (p : PMF α) (f : α → β) (F : β → ℝ≥0∞) : ex (p.map f) F = ex p (fun a => F (f a)) := by
  rw [PMF.map, ex_bind]; simp only [Function.comp, ex_pure]

theorem ex_mono (p : PMF α) {F G : α → ℝ≥0∞} (h : ∀ x, F x ≤ G x) : ex p F ≤ ex p G :=
  ENNReal.tsum_le_tsum fun x => by gcongr; exact h x

theorem ex_const (p : PMF α) (c : ℝ≥0∞) : ex p (fun _ => c) = c := by
  simp [ex, ENNReal.tsum_mul_right, PMF.tsum_coe]

theorem ex_add (p : PMF α) (F G : α → ℝ≥0∞) : ex p (fun x => F x + G x) = ex p F + ex p G := by
  simp [ex, mul_add, ENNReal.tsum_add]

theorem ex_mul_left (p : PMF α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) : ex p (fun x => c * F x) = c * ex p F := by
  simp only [ex, ← ENNReal.tsum_mul_left]; congr 1; ext x; ring

theorem ex_sum (p : PMF α) (s : Finset ι) (F : ι → α → ℝ≥0∞) :
    ex p (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, ex p (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [ex]
  | insert i s hi ih => simp only [Finset.sum_insert hi, ex_add, ih]

theorem ex_le_one (p : PMF α) {F : α → ℝ≥0∞} (h : ∀ x, F x ≤ 1) : ex p F ≤ 1 :=
  (ex_mono p h).trans (ex_const p 1).le

theorem ex_ne_top (p : PMF α) {F : α → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ∀ x, F x ≤ c) : ex p F ≠ ∞ :=
  ne_top_of_le_ne_top hc ((ex_mono p h).trans (ex_const p c).le)

/-- A probability is the mean of an indicator. -/
theorem apply_eq_ex (p : PMF α) (a : α) : p a = ex p (fun x => if x = a then 1 else 0) := by
  simp only [ex, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single a (fun b hb => by simp [hb])]; simp

theorem toOuterMeasure_eq_ex (p : PMF α) (s : Set α) : p.toOuterMeasure s = ex p (s.indicator 1) := by
  rw [PMF.toOuterMeasure_apply]; simp only [ex]; congr 1; ext x
  by_cases h : x ∈ s <;> simp [h]

/-- The mean of a product under independent draws is the product of the means. -/
theorem ex_each_prod : ∀ (n : ℕ) (f : Fin n → PMF β) (g : Fin n → β → ℝ≥0∞),
    ex (each n f) (fun σ => ∏ i, g i (σ i)) = ∏ i, ex (f i) (g i)
  | 0, f, g => by
    rw [show (each 0 f : PMF _) = PMF.pure Fin.elim0 from rfl, ex_pure]; simp
  | n + 1, f, g => by
    rw [show (each (n + 1) f : PMF _) = (f 0).bind fun a => (each n fun i => f i.succ).bind fun v =>
      PMF.pure (Fin.cons a v) from rfl, Fin.prod_univ_succ, ex_bind]
    simp only [ex_bind, ex_pure, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [ex_mul_left]
    rw [ex_each_prod n]
    simp only [ex, ← ENNReal.tsum_mul_right, mul_assoc]

end LowerBounds.Trapdoor
