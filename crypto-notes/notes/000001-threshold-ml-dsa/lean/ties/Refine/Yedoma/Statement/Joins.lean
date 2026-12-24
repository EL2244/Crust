import Refine.Yedoma.Statement.BatchSafe
/-! # A preparer starts a batch on its own request only -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std yedoma

/-- **A batch starts on a request for the own key**, with no outsider and with the own salt at the own place, and under a sealed profile on
sealed keys alone. The print of the salt is not read. -/
def StartsOwn : Prop := ∀ [Engine] E, Laws E → ∀ (G : Group) k salt r (o : Order) carried a, SeedEngine.Either k → o.Formed →
  (∀ x ∈ carried, Part.Fits G.profile x) → Batch.start G k salt r o carried = some (.ok a) →
  SeedEngine.Admits r k salt ∧ r.kid = G.kid ∧ r.outsiders = 0#u32 ∧ (G.profile.Sealed → k.«seal».isSome)

end Refine.Yedoma
