import Graupel.Trace.Proof.LastAll
import Graupel.Trace.Proof.Lifted
import Graupel.Trace.Witness.Claims
import Graupel.Trace.Witness.Last
/-! # The top theorems on the lists of calls -/
namespace Graupel.Trace
theorem held : Claims ∧ Witnesses := ⟨claims, witnesses⟩
theorem lifted : Lifted := lifts
theorem Last.held : Last.Claims ∧ Last.Witnesses := ⟨Last.claims, Last.witnesses⟩
end Graupel.Trace
