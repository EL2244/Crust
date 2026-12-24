import RobustTables.Proof.Rate.Plan
import Common.Tools.OracleTable

/-! # Calls of a random table that nobody reads -/
noncomputable section
namespace RobustTables.Rate
open Common Function Classical
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem mean_lazy (d : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) : mean (lazy ν d T) φ = mean (lawWith (ro ν) d T) fun r => φ r.1 := by
  rw [lazy_eq_lawWith, mean_map]; rfl
theorem mean_lazy_seq (c : Prog Z V β) (f : β → Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lazy ν (c >>= f) T) φ = mean (lawWith (ro ν) c T) fun r => mean (lazy ν (f r.1) r.2) φ := by
  simp only [mean_lazy, mean_lawWith_seq]
theorem mean_lazy_map (f : β → α) (c : Prog Z V β) (T : Tab V) (φ : α → ℝ≥0∞) : mean (lazy ν (f <$> c) T) φ = mean (lazy ν c T) fun b => φ (f b) := by
  simp only [mean_lazy, mean_lawWith_map]
theorem mean_lazy_pure (a : α) (T : Tab V) (φ : α → ℝ≥0∞) : mean (lazy ν (pure a) T) φ = φ a := mean_pure _ _
/-- A missing value may be drawn first. -/
theorem lazy_early (z : Z) (d : Prog Z V α) {T : Tab V} (h : T z = none) (φ : α → ℝ≥0∞) :
    mean (lazy ν d T) φ = mean (ν z) fun v => mean (lazy ν d (update T z (some v))) φ := by
  simp only [mean_lazy]
  exact ro_early ν z d T h (φ := fun r => φ r.1) fun _ _ _ => rfl
theorem touch_one (z : Z) (d : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) : mean (ro ν z T) (fun r => mean (lazy ν d r.2) φ) = mean (lazy ν d T) φ := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, mean_map, lazy_early ν z d h]
  · rw [ro_some ν h, mean_pure]

theorem touch : Touch := fun Z α V ν β c d T φ => by
  induction c generalizing T with
  | ret a => exact mean_pure _ _
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b T).trans (mean_const _ _))
  | ask x k ih => exact (mean_bind ..).trans ((mean_congr _ fun r _ => ih r.1 r.2).trans (touch_one ν x d T φ))

end RobustTables.Rate
