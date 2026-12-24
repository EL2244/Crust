import Refine.SeedEngine.Statement.PlaceRows
import Refine.SeedEngine.Statement.Build
/-! # The plans of the builder keep the rules on the panels of forms -/
namespace Refine.SeedEngine.Batch.Build

/-- **Each place with a form has its slot and enough senders** in each plan that finish gives on a program of Built. -/
def BuiltPanels : Prop := ∀ c n, Built c n → ∀ P ∈ finish c, Panels P

end Refine.SeedEngine.Batch.Build
