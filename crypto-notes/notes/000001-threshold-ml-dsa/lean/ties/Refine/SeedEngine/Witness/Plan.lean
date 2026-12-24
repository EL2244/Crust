import Refine.SeedEngine.Witness.DecideRun
import Refine.SeedEngine.Witness.Plans.Adder
import Refine.SeedEngine.Witness.Plans.Sums
import Refine.SeedEngine.Witness.Plans.Spread
import Refine.SeedEngine.Witness.Plans.Products
import Refine.SeedEngine.Witness.Plans.Flat
/-! # Plans of the crate's tests keep the rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

/-- The five plans, two of them with an outsider. -/
def plans : List Plan := [adder, sums, spread, products, flat]
theorem rules_met : ∀ P ∈ plans, RunOk P ∧ FlowOk P ∧ TiesOk P := by decide +kernel
theorem fields_met : ∀ P ∈ plans, OnFields P := by decide +kernel
theorem link_met : ∀ P ∈ [adder, sums, spread], LinkOk P := by decide +kernel
/-- Controls: a plan that lacks its last round, its first region, its first line or its link breaks the rules. -/
theorem plain_fails : ¬ Plain { sums with rounds := v sums.rounds.val.dropLast } ∧ ¬ Plain { adder with regions := v adder.regions.val.tail } ∧
    ¬ Check.CheckOk { spread with lines := v spread.lines.val.tail } ∧ ¬ LinkOk products := by decide +kernel

end Refine.SeedEngine.Batch.Witness
