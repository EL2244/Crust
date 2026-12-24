import SeedEngine.Statement.Simulator
/-! # A carried wire that is named twice

No bound reads this test, since the rules on programs hold for all carried values. It serves the signers, which must not spend one item twice in a batch. -/
noncomputable section
namespace SeedEngine.Witness
open Common Setting

/-- **A party refuses a request that names one carried wire at two places,** in each state of the engine. -/
theorem twice_refused (G : Setting) [G.Chosen] (X : G.Profile) (s : G.Real) (i : G.H) (x : G.Name) (priv : G.Priv) (y : G.Request)
    (hx : X.parse x = some y) (k : G.S) (c c' : G.Car k) (ne : c ≠ c') (hc : (y.prog.reads k c).isSome) (hc' : (y.prog.reads k c').isSome)
    (same : y.source k c = y.source k c') : engine X (.start i x priv) s = pure (none, s) := by
  simp only [engine, hx]
  exact if_neg fun f => ne (f.2.2.2.2.2 k c c' hc hc' same)

end SeedEngine.Witness
