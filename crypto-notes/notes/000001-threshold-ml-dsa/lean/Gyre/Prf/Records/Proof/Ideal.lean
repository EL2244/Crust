import Gyre.Prf.Records.Proof.Links
import Gyre.Records.Quantum.Main
/-! # The bound at free families -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum Prog Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (suiteOf)
open Gyre.Band.Engine (band good opens)
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK]

/-- On the ideal service, down to the online game of either form of masks. -/
theorem ideal_le (w enc mat H E) (𝒜 : Typed.Adversary p π) (NG N a : ℕ) {e₁ x e₂ e₃ : ℝ} (fair : Typed.Lifted.Fair p π enc)
    (z₁ : 0 ≤ e₁) (zx : 0 ≤ x) (z₂ : 0 ≤ e₂) (z₃ : 0 ≤ e₃) (m : Meets 𝒜 a e₁ x e₂ e₃) :
    chance p.C True (Typed.Givers.client enc mat (suiteOf w) H E NG N 𝒜) ≤ rooted p π a e₁ x e₂ e₃ (∑ g ∈ range NG, below enc mat H E w 𝒜 N g) := by
  cases w
  · exact (Typed.Lifted.Main.hides p π enc mat H E 𝒜 NG N a e₁ x e₂ e₃ fair z₁ zx z₂ z₃ m).1
  have r := over_draw H E (fun rho s => Band.Circuit.Reduce.host H (rho, E rho) s) (seeds π)
    (fun z => Records.Late.game (format mat z.public) band H E NG N (Typed.Lifted.simulator z enc mat band H E 𝒜)) NG
    (fun g z => Records.Late.toAny (format mat z.public) H E band Band.Engine.ask g N (Typed.Lifted.simulator z enc mat band H E 𝒜))
    (fun B => (World.plain H E).Pr (Band.game _ false B)) (fun _ => Env.pr_nonneg _ _)
    (fun B => (Env.ofReal_pr _ _).trans (Band.Keyed.Lifted.band_mean H E B)) z₃ fun z =>
      (Records.Late.records_real (format mat z.public) H E (Typed.Lifted.simulator z enc mat band H E 𝒜) NG N good
        (fun rho s => Band.Circuit.Reduce.host H (rho, E rho) s) Band.Engine.ask (fun _ _ => trivial) Records.Late.keeps Records.Late.routes
        Records.Late.step_holds Records.Late.hooks Records.Late.ends Records.Late.blanks fair.1
        (fun a => Gyre.Late.Chain.noDraw (code_plain mat z.public a)) (fun B => (World.plain H E).Pr (Band.game _ false B)) (fun _ => Env.pr_nonneg _ _)
        (fun B => (Env.ofReal_pr _ _).trans (Band.Keyed.Lifted.band_mean H E B)) fun g B => Band.Reshare.middle_band H E g N good opens B).trans
      (add_le_add_right (passes_any Records.Late.keeps good enc mat H E 𝒜 a fair.1 (fun k => (m k).1) e₃ z₃ (fun k => (m k).2.2.2) z) _)
  exact down_any splits conceals (scrubs_of Scrub.nearStep Scrub.cleanStep) redraws follows good enc mat H E 𝒜 NG N a fair z₁ zx z₂ m r
theorem onFamilies : OnFamilies := by
  intro w full p π _ _ enc mat H E A F F' NG N L a q d h r pre R fair hL caps ha m n cl term
  obtain ⟨o₁, o₂, o₃, -⟩ := outer_le A F' caps (sends_of ha) (parties_frugal enc mat H E w NG N) (parties_keys enc mat H E w NG N F' A.shadow ha)
  obtain ⟨i₁, i₂, i₃⟩ := inner_le enc mat H E w full A F NG N L a q d h r pre R hL caps ha
  exact ⟨o₁.trans (add_le_add_right ((ideal_le w enc mat H E A.shadow NG N a fair (by unfold collisions collisionBound; positivity) (by positivity)
    (by positivity) (by unfold Typed.Lifted.chains chainBound; positivity) (meets_shadow A caps ha)).trans (rooted_mono p π a (by positivity) i₁)) _),
    o₂, i₂, o₃, i₃⟩
end Gyre.Prf.Records
