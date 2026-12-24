import Rime.Mldsa87.Proof.HashBytes.WideSpec
import Common.Hops.Statement.ExpandA
/-! # Rime at ML-DSA-87 reads the streams of ExpandA as the shared model does -/
namespace Rime.Mldsa87.Wide

/-- The accepted triples and the values that these games read from a stream are those of the shared model. -/
theorem sameReading : taken = Common.ExpandA.taken ∧ rej = Common.ExpandA.rej ∧ intt = Common.ExpandA.intt := ⟨rfl, rfl, rfl⟩

end Rime.Mldsa87.Wide
