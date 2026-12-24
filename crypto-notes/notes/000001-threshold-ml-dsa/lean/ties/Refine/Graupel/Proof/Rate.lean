import Refine.Graupel.Statement.Rate
import Refine.Graupel.Proof.Tables
import Refine.Graupel.Proof.TablesGraupel
import Graupel.Main
/-! # The model's rates, on the crate's calls -/
noncomputable section
namespace Refine.Graupel
open Common _root_.Graupel Graupel.Luck Graupel.Live Finset MeasureTheory

theorem signsAt_of (h : Delivers) {D : Deployment} {t C I msg} (hr : D.Runs t C I msg) {ε x : ℝ} (hε : 0 ≤ ε)
    (hE : D.E.Correct ε) (hx : x ≤ luck D.F D.T D.N C t I msg) : D.SignsAt t C I msg (x - (ε + 2 ^ (-193 : ℝ))) := by
  obtain ⟨-, h1, h2, h3⟩ := h.1 D t C I msg hr.1
  exact ⟨_, h2, fun O => h1 O (hr.2 O), fun O => Env.pr_nonneg _ _, measurable_pr_oracle _, by linarith [h3 ε hε hE]⟩
theorem atRates_of {B B' : Bound} (h : ∀ n r l, B n r l → B' n r l) : AtRates B → AtRates B' :=
  fun ⟨⟨a, b, c, d⟩, ⟨e, f, g, i, j⟩, k, l, m, n, o⟩ => ⟨⟨h _ _ _ a, h _ _ _ b, h _ _ _ c, h _ _ _ d⟩,
    ⟨h _ _ _ e, h _ _ _ f, h _ _ _ g, h _ _ _ i, h _ _ _ j⟩, h _ _ _ k, h _ _ _ l, h _ _ _ m, h _ _ _ n, h _ _ _ o⟩
theorem rate_of (h : Delivers) : Rate := by
  refine ⟨atRates_of (fun n r l b D t C I msg ε a hr hn ha hε hE hR => ?_) luck_rate.1,
    atRates_of (fun n r l b D t C I msg ε P p η a hr hn ha hε hE hP => ?_) luck_rate.2⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hr.1
    exact signsAt_of h hr hε hE ((b D.E D.F D.T D.N C t I msg h1 h2 h3 h4 h5 ε a D.sizes.2.2 hn ha hε hE (D.law _root_.Graupel.keyGenDist.support_nonempty.some.table).alike hR).trans
      (luck_kept ..))
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hr.1
    exact signsAt_of h hr hε hE ((b D.E D.F D.T D.N C t I msg h1 h2 h3 h4 h5 ε P p η a D.sizes.2.2 hn ha hε hE (D.law _root_.Graupel.keyGenDist.support_nonempty.some.table).alike hP).trans
      (luck_kept ..))
end Refine.Graupel
