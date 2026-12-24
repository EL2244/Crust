import ShortLived.Proof.Top
import ShortLived.Proof.Sets
import ShortLived.Proof.Laws
import ShortLived.Proof.Ahead
import ShortLived.Proof.Keeps
import ShortLived.Proof.Copies
import ShortLived.Proof.Returns
import ShortLived.Proof.Deconvolves
import ShortLived.Proof.Ends
import ShortLived.Proof.Ledger
import ShortLived.Proof.QuantumLayer
import ShortLived.Proof.AtRows
import ShortLived.Proof.ManyTop
import ShortLived.Proof.ManyEnd
import ShortLived.Proof.ManyRows
import ShortLived.Proof.ManyQuantum
import ShortLived.Proof.VeiledTop
import ShortLived.Proof.VeiledDefer
import ShortLived.Proof.AnsweredTop
import ShortLived.Proof.AnsweredGuess
import ShortLived.Proof.AnsweredCovers
import ShortLived.Proof.AnsweredQuantum
import Common.Hops.Main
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
theorem veiling : Veiled.Veiling := Veiled.veiling
theorem deferring : Veiled.Deferring := Veiled.deferring
end ShortLived
