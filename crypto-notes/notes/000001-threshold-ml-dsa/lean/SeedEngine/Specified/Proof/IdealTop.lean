import SeedEngine.Specified.Proof.IdealWorlds
/-! The ideal world lies near the plain ideal world behind the layer, given the step for code in query form. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting Streaming

theorem fromPlain_of (step : HopsStep) (watch : WatchIdeal) (parts : ClockLayer) : FromPlain :=
    fun G _ Y S X _ M C z ⟨short, few, blind⟩ most I F α A N p m hA => by
  have low : behind X I C F (Setting.ideal X M) A = (unif (G.Dg → G.Stream)).bind fun t =>
      hopsLowWorld X I C F (idealCode X M S) idealMark idealStage (idealFirst t) A := by
    simp only [behind, hopsLowWorld, hopsPlain, ideal_law, parts G Y S X, ← watch G X M, lookLaw, low_eq]
    rw [PMF.bind_comm (unif (G.Dg → G.Stream))]
    exact congrArg _ (funext fun ω => PMF.bind_comm ..)
  rw [high_eq, low]
  exact statDist_bind_right _ fun t _ => (step G Y S X I C F _ _ _ _ _ short z (idealFit blind) few most _ (inv_first t) α A N _ m
    (keeps_more hA N.steps)).trans (hopsCost_le ..)

end SeedEngine.Specified.Proof
