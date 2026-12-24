import Graupel.Trace.Proof.LastDigest
import Graupel.Trace.Proof.LastLists
import Graupel.Trace.Proof.LastWeighed
/-! # The claims on the last stage hold -/
namespace Graupel.Trace.Last
theorem claims : Claims := ⟨⟨solved, listed⟩, ⟨meant, digests⟩, weighed⟩
end Graupel.Trace.Last
