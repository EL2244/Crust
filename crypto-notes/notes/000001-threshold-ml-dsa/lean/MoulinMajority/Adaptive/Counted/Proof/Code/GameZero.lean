import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
/-! # The dithers of a run that has drawn none -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
theorem diths0_made : Made (2 ^ 9) fun g => ∀ E v, Ev E v (0 : ℕ → Pair) diths g (2 ^ 20) :=
  ⟨_, fun E v => by
    have z : ∀ v, Ev E v (0 : ℤ) (sized 70) (.pair (.num 0) (.num 0)) 3 := fun _ => ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
    have g₀ := ev_fin_fits (E := E) (v := v) (f := (0 : Pair).1) (N := 1280) (r := sized 70) (ev_upto (by decide)) fun _ => z _
    have g₁ := ev_fin_fits (E := E) (v := v) (f := (0 : Pair).2) (N := 1536) (r := sized 70) (ev_upto (by decide)) fun _ => z _
    have g₂ : Ev E v (0 : Pair) (pairs 70) _ _ := (g₀.two g₁).as (by
      rintro _ ⟨_, _, rfl, p, p'⟩; exact ⟨⟨p.1, p'.1⟩, by have := p.2; have := p'.2; simp only [Val.size]; omega⟩)
    exact (g₂.keep fun u q => (ev_lower_fits (f := (0 : ℕ → Pair)) (N := 64) (ev_upto (by decide)) fun _ _ => (ev_snd q).inRound).as
      fun _ p => ⟨p.2.trans (by decide), p.1⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
