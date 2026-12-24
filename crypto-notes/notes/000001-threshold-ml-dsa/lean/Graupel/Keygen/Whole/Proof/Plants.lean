import Graupel.Keygen.Whole.Proof.Plan
/-! # Key generation: the oracles' answers on the coins may be drawn before the run -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Checks (Bits Weights)
open scoped ENNReal
namespace Planting
theorem early {Z α : Type} {V : Z → Type} [DecidableEq Z] (ν : (z : Z) → PMF (V z)) (z₀ : Z) (p : Prog Z V α) (T : Tab V)
    (h₀ : T z₀ = none) (φ : α → ℝ≥0∞) : mean (lawWith (ro ν) p T) (fun r => φ r.1) =
      mean (ν z₀) fun v => mean (lawWith (ro ν) p (update T z₀ (some v))) fun r => φ r.1 := by
  convert ro_early ν z₀ p T h₀ (φ := fun r => φ r.1) fun _ _ _ => rfl
/-- The six answers, and the public values that they form with the coins. -/
def answers : PMF (Mat × Halves × Bits × Weights layout × (Form → Moulin.F)) := do
  pure (← unif _, ← unif _, ← unif _, ← unif _, ← unif _)
def withCoins (ω : Fin 4 → Coin) (y : Mat × Halves × Bits × Weights layout × (Form → Moulin.F)) : Public :=
  ⟨ω, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩
theorem mean_law (g : Public → ℝ≥0∞) :
    mean Public.law g = mean (unif (Fin 4 → Coin)) fun ω => mean answers fun y => g (withCoins ω y) := by
  simp only [Public.law, answers, mean_bind', mean_pure', withCoins]
theorem planted {α : Type} (p : Code α) (ω : Fin 4 → Coin) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro dist) p fun _ => none) (fun r => φ r.1) =
      mean answers fun y => mean (lawWith (ro dist) p (withCoins ω y).planted) fun r => φ r.1 := by
  simp only [answers, mean_bind', mean_pure']
  refine (early dist (.inl (.expandA ((ω 0).bytes 10))) p _ rfl φ).trans (congrArg _ (funext fun A => ?_))
  refine Eq.trans ?_ (mean_unif_prod _).symm
  refine (early dist (.inl (.halvesSk ((ω 0).bytes 12))) p _ (by simp) φ).trans (congrArg _ (funext fun a => ?_))
  refine (early dist (.inl (.halvesOk ((ω 0).bytes 12))) p _ (by simp) φ).trans (congrArg _ (funext fun a' => ?_))
  refine (early dist (.inr (.projection (ω 1))) p _ (by simp) φ).trans (congrArg _ (funext fun b => ?_))
  refine (early dist (.inr (.claims (ω 2))) p _ (by simp) φ).trans (congrArg _ (funext fun w => ?_))
  exact early dist (.inr (.forms (ω 3))) p _ (by simp) φ
end Planting
open Planting
theorem plants : Plants := fun T N C loads E F A φ => by
  have one (κ f ω R) : mean (outcome T N C loads F A (fun _ => none) (real κ f) ω R 0) (φ κ f ω R) = mean answers fun y =>
      mean (outcome T N C loads F A (withCoins ω y).planted (real κ f) ω R 0) (φ κ f ω R) := by
    simp only [outcome, mean_map]; exact planted ..
  rw [mean_law, overall]
  simp only [one]
  refine ((congrArg _ (funext fun κ => mean_comm ..)).trans (mean_comm ..)).trans (congrArg _ (funext fun ω => ?_))
  refine Eq.trans ?_ (mean_comm ..)
  refine congrArg _ (funext fun κ => Eq.trans ?_ (mean_comm ..))
  exact congrArg _ (funext fun f => mean_comm ..)
end Graupel.Keygen.Whole
