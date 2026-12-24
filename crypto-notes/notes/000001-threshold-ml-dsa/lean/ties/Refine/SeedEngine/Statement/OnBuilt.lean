import Refine.SeedEngine.Statement.OnSlots
import Refine.SeedEngine.Statement.Spreads
/-! # The plans of the builder keep the rules of the machine on parts and slots -/
namespace Refine.SeedEngine.Batch.OnSlots

/-- Each plan that finish gives on a program of Spread with no tie and no guards keeps these rules. -/
def Built : Prop := Words64 → ∀ c n, Spread.Built c n → c.plan.ties.val = [] → c.plan.seals = none → ∀ P ∈ Spread.finish c, Runnable P ∧ Flows P

end Refine.SeedEngine.Batch.OnSlots
