import Ml87.ShortLived.Proof.Top
import Ml87.ShortLived.Proof.Sets
import Ml87.ShortLived.Proof.Laws
import Ml87.ShortLived.Proof.Ahead
import Ml87.ShortLived.Proof.Keeps
import Ml87.ShortLived.Proof.Copies
import Ml87.ShortLived.Proof.Returns
import Ml87.ShortLived.Proof.Deconvolves
import Ml87.ShortLived.Proof.Ends
import Ml87.ShortLived.Proof.Ledger
import Ml87.ShortLived.Proof.QuantumLayer
import Ml87.ShortLived.Proof.AtRows
import Ml87.ShortLived.Proof.ManyTop
import Ml87.ShortLived.Proof.ManyEnd
import Ml87.ShortLived.Proof.ManyRows
import Ml87.ShortLived.Proof.ManyQuantum
import Ml87.ShortLived.Proof.VeiledTop
import Ml87.ShortLived.Proof.VeiledDefer
import Ml87.ShortLived.Proof.AnsweredTop
import Ml87.ShortLived.Proof.AnsweredGuess
import Ml87.ShortLived.Proof.AnsweredCovers
import Ml87.ShortLived.Proof.AnsweredQuantum
import Ml87.Common.Hops.Main
-- A copy of `ShortLived.Main` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The tops of ShortLived -/
namespace ShortLived
open Plan
theorem bound : Bound := bound_of sets laws_step ahead_step keeps_step copies deconvolves returns ends
theorem boundRules : BoundRules := boundRules_of setsRules laws_step ahead_step keeps_step copies deconvolves returns ends
theorem boundQuantum : BoundQuantum := fun S W eS μ fit 𝒜 q d h w caps out =>
  boundRules S W eS μ fit 𝒜.shadow w _ out ((Common.Hop.rulesMeet _ _ _ _ _).2 𝒜 q d h caps)
theorem solvers : Solvers := Layers.solvers
theorem chargeBounds' : ChargeBounds := chargeBounds
theorem rowsFit : RowsFit := Rows.rowsFit
theorem atRows : AtRows := Rows.atRows bound
theorem atRowsQuantum : AtRowsQuantum := Rows.atRowsQuantum boundRules Common.Hop.rulesMeet
theorem Many.bound : Many.Bound := Many.Plan.bound_of_ends Many.Plan.ends
theorem Many.boundRules : Many.BoundRules := Many.Plan.boundRules_of Many.Plan.endsRules
theorem Many.atRows : Many.AtRows := Many.atRows_of Many.bound
theorem Many.atRowsQuantum : Many.AtRowsQuantum := Many.atRowsQuantum_of Many.boundRules Common.Hop.rulesMeet
theorem rowsSplit : Many.RowsSplit := Many.rowsSplit_all
theorem Many.solvers : Many.Solvers := Many.solvers_all
theorem Many.boundQuantum : Many.BoundQuantum := Many.boundQuantum_of Many.boundRules
theorem Answered.bound : Answered.Bound := Answered.bound_of Answered.guess
theorem Answered.boundRules : Answered.BoundRules := Answered.boundRules_of Answered.guess
theorem Answered.boundQuantum : Answered.BoundQuantum := Answered.boundQuantum_of Answered.boundRules
end ShortLived
