import Ml87.Nilas.Proof.Steps.All
import Ml87.Nilas.Proof.Steps.Chance
import Ml87.Nilas.Proof.Steps.Quantum
import Ml87.Nilas.Proof.Steps.Rows
import Ml87.Nilas.Proof.UAll
import Ml87.Nilas.Proof.UFew
import Ml87.Nilas.Proof.LeakQuantum
import Ml87.Nilas.Proof.LeakWholeQuantum
import Ml87.Nilas.Statement.RowsU
import Common.Threshold.Abort
import Ml87.Nilas.Proof.Plan
import Ml87.Nilas.Proof.Runs
import Ml87.Nilas.Proof.Calls
import Ml87.Nilas.Proof.SplitTools
import Ml87.Nilas.Proof.Collides
import Ml87.Common.Tools.Prog
import Ml87.Common.Ladder.Proof.Law
import Ml87.Nilas.Proof.BoxKeys
import Ml87.Common.Hops.Main
import Ml87.Nilas.Statement.QuantumU
import Common.Threshold
import Ml87.Common.Hardness
import Common.Laws
import Common.Threshold.Statement.Guess
import Ml87.Common.Threshold.Proof.Simulate
import Ml87.Common.Tools.Law
import Common.Threshold.Statement.Copies
import Common.Threshold.Statement.Adaptive
import Common.Threshold.Statement.History
import Ml87.Nilas.Proof.URows
import Ml87.Nilas.Proof.Correct
import Ml87.Nilas.Proof.SingleUse
import Ml87.Nilas.Proof.Fits
import Ml87.Nilas.Proof.LateTop
import Ml87.Nilas.Proof.CountTop
import Ml87.Nilas.Proof.CountSplits
import Ml87.Nilas.Proof.CountLate
import Ml87.Nilas.Proof.CountRows
import Ml87.Nilas.Proof.CountQuantum
import Ml87.Nilas.Proof.CountJoins
import Ml87.Nilas.Proof.SentTop
import Ml87.Nilas.Proof.SentWider
-- A copy of `Nilas.Main` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The tops of Nilas -/
namespace Nilas
theorem bound : Bound := Steps.bound_all
theorem covers : Covers := Steps.chance_le
theorem boundRules : BoundRules := Steps.boundRules_all
theorem boundQuantum : BoundQuantum := Steps.boundQuantum_of Steps.boundRules_all
theorem atRows : AtRows := Steps.atRows Steps.bound_all
theorem atRowsQuantum : AtRowsQuantum := Steps.atRowsQuantum Steps.boundRules_all Common.Hop.rulesMeet
theorem U.bound : U.Bound := U.bound_all
theorem U.boundRules : U.BoundRules := U.boundRules_all
theorem U.boundQuantum : U.BoundQuantum := U.boundQuantum_of U.boundRules_all
theorem U.atRows : U.AtRows := U.atRows_of U.bound_all
theorem U.atRowsQuantum : U.AtRowsQuantum := U.atRowsQuantum_of U.boundRules_all Common.Hop.rulesMeet
theorem U.boundFew : U.BoundFew := U.Dropped.boundFew_of U.bound
theorem U.atRowsFew : U.AtRowsFew := U.Dropped.atRowsFew_of U.atRows
theorem U.atRowsFewQuantum : U.AtRowsFewQuantum := U.Dropped.atRowsFewQuantum_of U.atRowsQuantum
theorem Leak.bound : Leak.Bound := Leak.bound_all
theorem Leak.covers : Leak.Covers := Leak.covers_all
theorem Leak.boundRules : Leak.BoundRules := Leak.boundRules_all
theorem Leak.boundQuantum : Leak.BoundQuantum := Leak.boundQuantum_all
theorem Leak.atRows : Leak.AtRows := Leak.atRows_all
theorem Leak.atRowsQuantum : Leak.AtRowsQuantum := Leak.atRowsQuantum_all
theorem Leak.solvers : Leak.Solvers := Leak.solvers_all
theorem Leak.gathers : Leak.Gathers := Leak.gathers_all
theorem Late.covers : Late.Covers := LateSteps.coversL
theorem Count.bound : Count.Bound := Count.bound_of Count.splits Count.fromLate ShortLived.Answered.bound
theorem Count.covers : Count.Covers := Count.covers_all
theorem Count.noLeak : Count.NoLeak := Count.noLeak_all
theorem Count.boundRules : Count.BoundRules := Count.boundRules_of Count.splits Count.fromLate ShortLived.Answered.boundRules
theorem Count.boundQuantum : Count.BoundQuantum := Count.boundQuantum_of Count.boundRules
theorem Count.atRows : Count.AtRows := Count.atRows_of Count.bound
theorem Count.atRowsQuantum : Count.AtRowsQuantum := Count.atRowsQuantum_of Count.boundRules
theorem Count.solvers : Count.Solvers := Count.solvers_all
theorem Count.digests : Count.Digests := Count.digests_all
theorem Count.joins : Count.Joins := Count.joins_all
theorem Sent.bound : Sent.Bound := Sent.bound_all
theorem Sent.covers : Sent.Covers := Sent.covers_all
theorem Sent.wider : Sent.Wider := Sent.Wide.wider
theorem Sent.pointwise : Sent.Pointwise := Sent.Wide.pointwise
theorem Sent.noLeak : Sent.NoLeak := Sent.noLeak_all
theorem Sent.boundRules : Sent.BoundRules := Sent.boundRules_all
theorem Sent.boundQuantum : Sent.BoundQuantum := Sent.boundQuantum_all
theorem Sent.atRows : Sent.AtRows := Sent.atRows_all
theorem Sent.atRowsQuantum : Sent.AtRowsQuantum := Sent.atRowsQuantum_all
theorem Leak.boundU : Leak.BoundU := Leak.boundU_all
theorem Leak.boundRulesU : Leak.BoundRulesU := Leak.boundRulesU_all
theorem Leak.boundQuantumU : Leak.BoundQuantumU := Leak.boundQuantumU_all
theorem Leak.solversU : Leak.SolversU := Leak.solversU_all
theorem Leak.atRowsU : Leak.AtRowsU := Leak.atRowsU_all
theorem correct : Correct := correct_all
theorem fairBlame : FairBlame := fairBlame_all
theorem coordinatorFits : CoordinatorFits := coordinatorFits_all
theorem singleUse : SingleUse := Once.singleUse
theorem solvers : Solvers := Steps.solvers
end Nilas
