import Freshet.Dealing.Statement.Joined
/-! # Freshet: what the reduction to the views carries besides a forgery

`Simulates` bounds a forgery by a win of the views game under `toViews`. Such a bound says little if the views game is also won
on runs that forge nothing. The three claims here say when it is won, for each adversary and up to the loss of the dealing.

* `VotesCarry`: honest finalize votes reach the views game. If the first session that holds the card's key has `N - 2f` of them
  on the output's block (`Consented`), the views game is lost.
* `RestCarries`: if the output passes with an honest vouch and without this consent, the views game is won. So on runs whose output
  passes with an honest vouch, consent decides the views game.
* `PassCarries`: an output that passes with an honest vouch is valid in the views game.

Three limits. First, consent is not the same as no forgery. A forgery counts votes under the key in all sessions. If two sessions
hold one key, the session that is picked may not be the one that voted, and the views game is then won on a run that forges
nothing. No claim bounds this event for all adversaries, and the forgery bounds do not need it. Second, no claim says that the
views game is lost on a run whose output fails, for instance at its card. Third, outputs that pass are witnessed only with
lots that are 0 and a toy identity scheme.

The claims are for the preparation's game. `Showing.Reduces` and `Unnumbered.Reduces` hold for each event, so they bring these events
down from the games above. `Dealing.Witness.TwoSessions` runs a coordinator through the claims in two sessions on one view. It shows
the first limit with lots that are 0, and bounds its chance at the design's widths. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The first session in which an honest party of the card holds the card's key (`served`) has `N - 2f` honest finalize votes on
the output's block, in the view of that block. -/
def Ending.Consented (e : Ending G) : Prop := ∃ κ ∈ served e.a e.s e.F, ∃ v, G.global κ v = G.view e.F.M ∧
  G.N - 2 * G.f ≤ #{l | l ∉ G.C ∧ (e.s.proc κ l).v3 v = some e.F.M}
/-- The finalization passes, and an honest party of its card vouched for the card's string. -/
def Ending.Passed (e : Ending G) : Prop :=
  e.ok ∧ ∃ n, e.F.who n ∉ G.C ∧ (e.F.who n, G.str e.F.pk e.F.terms) ∈ e.s.vouched

/-- **Votes carry.** The views game under `toViews` is won at most as often as a run ends without this consent, plus the loss
of the dealing. -/
def VotesCarry : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  Views.chance G.views Views.fewFinal (toViews 𝒜) ≤ 1 - chance 𝒜 Ending.Consented + lossDeal G (qh + qm * G.perMove)
/-- **The rest carries.** The views game under `toViews` is won at least as often as a finalization passes with an honest vouch and
without this consent, less the loss of the dealing. -/
def RestCarries : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 (fun e => e.Passed ∧ ¬ e.Consented) ≤
    Views.chance G.views Views.fewFinal (toViews 𝒜) + lossDeal G (qh + qm * G.perMove)
/-- **A passing finalization carries.** With the rule of consent struck out, the views game under `toViews` is won at least as
often as a finalization passes with an honest vouch, less the loss of the dealing. -/
def PassCarries : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.Passed ≤ Views.chance G.views (fun _ _ => True) (toViews 𝒜) + lossDeal G (qh + qm * G.perMove)
end Freshet.Dealing
