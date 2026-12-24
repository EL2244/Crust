import Honest.BEnd
import Honest.FKey
import Honest.KRare
/-! Honest key generation. -/
namespace Threshold.Moulin.Hon
theorem keygen_spec : Keygen := keygen_ok E2E.Hon.trueK
/-- **Honest key generation, on the program text.** -/
theorem honest_keygen : KeygenC := keygenC keygen_spec
end Threshold.Moulin.Hon
