import Ml87.Glaze.JointTest.Statement.Core
-- A copy of `JointTest.Statement.Near`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # A sampler that is near a covering one

The premises of `Forges` ask that the simulator's draw `tilted` covers the masses of an attempt at each point. A sampler with a cap on
its rounds, or with rounded masses, may cover them only up to a small remainder. The real game never reads `tilted`, and the simulator
draws from it at most once in each attempt. So a sampler within the statistical distance `s` of one that covers the masses serves too,
at the price of `s` for each attempt beside the key-only term. The model and the limits are those of `Statement/Core`. -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly

/-- **Forgery reduces to key-only forgery, with a near sampler.** The premises hold with the draws `t` in place of `T.tilted`. The forger
runs the simulator of `T`, which draws from `T.tilted` and never from `t`, so `t` need not be cheap. The other letters are those of
`Forges`, and `ForgerCalls` counts the forger's calls. -/
def ForgesNear : Prop := ∀ (T : Test) (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ)) (s : ℝ) (good : T.Known → Key → Prop)
  (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (R : ℝ)
  (A : T.Player (Bytes × Sig)) (q m : ℕ), Test.Meets { T with tilted := t } good n → 0 ≤ s →
  (∀ B e c, Fit c → statDist (t B e c) (T.tilted B e c) ≤ s) → 0 < N.L →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → A.Calls q m →
  T.forgery N (given deal pass) A ≤ spoilt (given deal pass) good + freshTerm n N q m + N.a * n.k ^ n.h * n.tail +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R *
      (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + N.a * s +
        (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)

end JointTest
