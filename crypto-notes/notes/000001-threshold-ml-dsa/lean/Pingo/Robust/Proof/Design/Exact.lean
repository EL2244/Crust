import Pingo.Robust.Statement.Design
import Pingo.Robust.Proof.Design.Shells
import Pingo.Scores.Proof.Meets

/-! # The exact draws with the new shells give the distribution of one signer -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open MeasureTheory Finset Classical JointTest JointTest.Proof Coin
open Scores (shell rank shift)
open Scores.Proof (measurable_latentOf measurable_direction measurable_spread shell_lt lintegral_toMeasure mean_look_look
  measurable_scoreLaw measurable_signer measurable_padded)
open Common
open scoped ENNReal

theorem lintegral_latent (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (σ : ℤ) {G : Glaze.Vec 257 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, G g ∂latent O σ = mean shift fun u =>
      ∫⁻ x, ∫⁻ ϱ, G (latentOf O (x, ϱ)) ∂within (shell (rank u σ)) ∂Glaze.sphereLaw 257 := by
  have := Glaze.sphereLaw_prob dim
  rw [latent, Measure.lintegral_bind Measurable.of_discrete.aemeasurable hG.aemeasurable, lintegral_toMeasure]
  refine mean_congr _ fun u _ => ?_
  have := within_prob (shell_lt (rank u σ))
  rw [lintegral_map hG (measurable_spread O), lintegral_prod_symm (fun a : ℝ × Glaze.Vec 257 => G (a.1 • O a.2))
    (hG.comp (measurable_spread O)).aemeasurable]
  rfl

/-- A mean over the first two draws, of a value that reads the nonce and the held distribution through a mean over it. -/
theorem mean_commit (r : Row) (tw : Twists) (A : Mat) (x : Part) (w : tw.W) {G : Glaze.Vec 257 → ℝ≥0∞} (hG : Measurable G)
    (Φ : Nonce × Held → ℝ≥0∞) (hΦ : ∀ (μ : Measure (Glaze.Vec 257 × ℝ)) [IsProbabilityMeasure μ],
      mean (look μ fun z => nonceLaw (images A) (x.party r 0) (latentOf (tw.turn w) z)) (fun y => Φ (y.1, tw.turn w, y.2)) =
        ∫⁻ z, G (latentOf (tw.turn w) z) ∂μ) :
    mean (exact r tw).fix (fun f => mean ((exact r tw).commit A x w f.1 f.2) Φ) = ∫⁻ g, G g ∂latent (tw.turn w) (tw.shift w) := by
  have := Glaze.sphereLaw_prob dim
  have m : Measurable fun z => G (latentOf (tw.turn w) z) := hG.comp (measurable_latentOf (tw.turn w))
  rw [lintegral_latent _ _ hG]
  simp only [exact, Pingo.exact, mean_bind', mean_pure', mean_map']
  refine mean_congr _ fun u _ => ?_
  have : IsProbabilityMeasure (within (shell (rank u (tw.shift w)))) := within_prob (shell_lt _)
  have e := mean_look_lintegral (Glaze.sphereLaw 257) measurable_direction
    (φ := fun _ x => ∫⁻ ϱ, G (latentOf (tw.turn w) (x, ϱ)) ∂within (shell (rank u (tw.shift w)))) fun _ => m.lintegral_prod_right'
  simp only [mean_const] at e
  rw [← e]
  refine mean_congr _ fun a ha => ?_
  have := look_prob _ measurable_direction a ha
  rw [Measure.map_map measurable_fst measurable_prodMk_right, show Prod.fst ∘ (fun x : Glaze.Vec 257 => (x, (0 : ℝ))) = id from rfl,
    Measure.map_id, hΦ, lintegral_prod _ m.aemeasurable]

variable {r : Row} {tw : Twists} {A : Mat} {x : Part} {c : Challenge} {η : ℝ}

theorem mean_both (h1 : η < 1) (h : Honest (images A) η (x.party r c)) (w : tw.W) (g : Nonce → ℤ → ℝ≥0∞) :
    mean (exact r tw).fix (fun f => mean ((exact r tw).commit A x w f.1 f.2) fun y =>
      mean ((exact r tw).score x c y.2) fun n => g y.1 n.1) =
    mean (Scores.signer (images A) (x.party r c) (latent (tw.turn w) (tw.shift w))) fun z => g z.1 z.2 := by
  have := (latent_bounded (tw.turn w) (tw.shift w)).1
  have mn := measurable_nonceLaw h.2.1 h.2.2 h1
  have ms := fun n => (measurable_scoreLaw n).comp (measurable_padded (x.party r c))
  rw [Scores.signer, mean_mix _ (measurable_signer h.2.1 h.2.2 h1)]
  simp only [mean_bind', mean_pure']
  refine mean_commit r tw A x w (measurable_mean mn (φ := fun z y => mean (Scores.scoreLaw ((x.party r c).padded z)) (g y))
    fun y => measurable_mean ms (φ := fun _ => g y) fun _ => measurable_const) _ fun μ _ => ?_
  simp only [exact, Pingo.exact, mean_map']
  exact mean_look_look μ (fun y => (mn y).comp (measurable_latentOf _)) (fun n => (ms n).comp (measurable_latentOf _)) g

theorem mean_drawn (h1 : η < 1) (hn : (noise (x.party r 0)).PosDef) (h : (images A).Smooth (noise (x.party r 0)) η) (w : tw.W)
    (g : Nonce → ℝ≥0∞) : mean (exact r tw).fix (fun f => mean ((exact r tw).commit A x w f.1 f.2) fun y => g y.1) =
    ∫⁻ z, mean (nonceLaw (images A) (x.party r 0) z) g ∂latent (tw.turn w) (tw.shift w) := by
  have mn := measurable_nonceLaw hn h h1
  refine mean_commit r tw A x w (measurable_mean mn (φ := fun _ => g) fun y => measurable_const) _ fun μ _ => ?_
  rw [look, mean_map, mean_mix _ fun y => (mn y).comp (measurable_latentOf _)]

end Pingo.Robust.Proof.Design
