import Rime.Model.ExpandA
import Common.Hops.Statement.ExpandA
/-! # Rime reads the streams of ExpandA as the shared model does -/
namespace Rime.Wide

/-- The accepted triples and the values that Rime's games read from a stream are those of the shared model. -/
theorem sameReading : taken = Common.ExpandA.taken ∧ rej = Common.ExpandA.rej ∧ intt = Common.ExpandA.intt := ⟨rfl, rfl, rfl⟩

end Rime.Wide
