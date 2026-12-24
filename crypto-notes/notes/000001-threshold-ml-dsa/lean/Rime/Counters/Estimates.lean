import Rime.Estimates.Proof.ExpandA.Game
import Common.Hops.Statement.ExpandA
/-! # The suites with estimates read the streams of ExpandA as the shared model does -/
namespace Rime.Estimates.Wide

/-- The accepted triples and the values that these games read from a stream are those of the shared model. -/
theorem sameReading : taken = Common.ExpandA.taken ∧ rej = Common.ExpandA.rej ∧ intt = Common.ExpandA.intt := ⟨rfl, rfl, rfl⟩

end Rime.Estimates.Wide
