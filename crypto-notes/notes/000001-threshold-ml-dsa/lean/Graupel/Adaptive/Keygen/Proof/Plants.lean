import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.Plants
/-! # The game with one party: the oracles' answers on the coins may be drawn before the run -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common
open Graupel.Keygen.Whole (Coin)
open Graupel.Keygen.Whole.Planting (early withCoins mean_law)
open scoped ENNReal
theorem mean_planted {α : Type} (p : Code α) (ω : Fin 4 → Coin) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro dist) p fun _ => none) (fun r => φ r.1) =
      mean Keygen.Whole.Planting.answers fun y => mean (lawWith (ro dist) p (planted (withCoins ω y))) fun r => φ r.1 := by
  simp only [Keygen.Whole.Planting.answers, mean_bind', mean_pure']
  refine (early dist (.inl (.inl (.expandA ((ω 0).bytes 10)))) p _ rfl φ).trans (congrArg _ (funext fun A => ?_))
  refine Eq.trans ?_ (mean_unif_prod _).symm
  refine (early dist (.inl (.inl (.halvesSk ((ω 0).bytes 12)))) p _ (by simp) φ).trans (congrArg _ (funext fun a => ?_))
  refine (early dist (.inl (.inl (.halvesOk ((ω 0).bytes 12)))) p _ (by simp) φ).trans (congrArg _ (funext fun a' => ?_))
  refine (early dist (.inr (.projection (ω 1))) p _ (by simp) φ).trans (congrArg _ (funext fun b => ?_))
  refine (early dist (.inr (.claims (ω 2))) p _ (by simp) φ).trans (congrArg _ (funext fun w => ?_))
  exact early dist (.inr (.forms (ω 3))) p _ (by simp) φ
theorem plants : Plants := fun T N h E F c B _ φ => by
  have one (κ f ω R) : mean (outcome T N h F c B (fun _ => none) (Keygen.Whole.real κ f) ω R 0) (φ κ f ω R) = mean Keygen.Whole.Planting.answers fun y =>
      mean (outcome T N h F c B (planted (withCoins ω y)) (Keygen.Whole.real κ f) ω R 0) (φ κ f ω R) := by
    simp only [outcome, mean_map]; exact mean_planted ..
  rw [mean_law, overall]
  simp only [one]
  refine ((congrArg _ (funext fun κ => mean_comm ..)).trans (mean_comm ..)).trans (congrArg _ (funext fun ω => ?_))
  refine Eq.trans ?_ (mean_comm ..)
  refine congrArg _ (funext fun κ => Eq.trans ?_ (mean_comm ..))
  exact congrArg _ (funext fun f => mean_comm ..)
end Graupel.Adaptive.Keygen
