import Ml87.Pingo.Proof.Base.Scores.Ends
import Ml87.Pingo.Statement.Base.Family
-- A copy of `Pingo.Scores.Proof.Exact`, cut to what is used here.
/-! # Means over held secrets, integrals over the latent, and measurability of the latent maps -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory Finset Classical JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Common
open scoped ENNReal

theorem lintegral_toMeasure {α : Type} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (f : α → ℝ≥0∞) : ∫⁻ a, f a ∂p.toMeasure = mean p f := by
  rw [lintegral_countable', mean]
  exact tsum_congr fun a => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

/-- Two values in a row from one held secret. -/
theorem mean_look_look {X β γ : Type} [MeasurableSpace X] [Inhabited β] [Countable β] [Inhabited γ] [Countable γ]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : X → PMF β} {l : X → PMF γ} (hk : ∀ b, Measurable fun x => k x b)
    (hl : ∀ c, Measurable fun x => l x c) (g : β → γ → ℝ≥0∞) :
    mean (look μ k) (fun y => mean (look y.2 l) fun n => g y.1 n.1) = ∫⁻ x, mean (k x) (fun y => mean (l x) (g y)) ∂μ := by
  rw [← mean_look_lintegral μ hk (φ := fun y x => mean (l x) (g y)) fun y => measurable_mean hl fun _ => measurable_const]
  refine mean_congr _ fun y hy => ?_
  haveI := look_prob μ hk y hy
  rw [look, mean_map, mean_mix _ hl]

theorem lintegral_latent' (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (σ : ℤ) {G : Glaze.Vec 257 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, G g ∂latent' 257 O σ = mean shift fun u =>
      ∫⁻ x, ∫⁻ ϱ, G (latentOf O (x, ϱ)) ∂radiusLaw (shell (rank u σ)) ∂Glaze.sphereLaw 257 := by
  haveI := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  rw [latent', Measure.lintegral_bind Measurable.of_discrete.aemeasurable hG.aemeasurable, lintegral_toMeasure]
  refine mean_congr _ fun u _ => ?_
  haveI := within'_prob _ (shell_lt (rank u σ))
  rw [lintegral_map hG (measurable_spread O), lintegral_prod_symm (fun a : ℝ × Glaze.Vec 257 => G (a.1 • O a.2))
    (hG.comp (measurable_spread O)).aemeasurable]
  rfl

theorem measurable_latentOf (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) : Measurable (latentOf O) :=
  (measurable_spread O).comp measurable_swap

theorem measurable_direction (a : Fin 257 → ℤ) :
    Measurable fun x : Glaze.Vec 257 => Squares.direction (fun t => ⌊2 ^ 80 * x t⌋) a :=
  (Measurable.of_discrete (f := fun v => Squares.direction v a)).comp
    (Measurable.of_eval fun t => Measurable.floor (by fun_prop))

variable {r : Row} {tw : Twists} {A : Mat} {x : Part} {c : Challenge} {η : ℝ}

end Pingo.Scores.Proof
