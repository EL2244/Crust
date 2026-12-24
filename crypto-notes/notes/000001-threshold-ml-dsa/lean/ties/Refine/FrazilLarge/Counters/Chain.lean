import Refine.Frazil.Counters.Chain
import Refine.FrazilLarge.Statement.Commit
/-! # The chain of the noise in `frazil-large` is found under the cap of the search -/
namespace Refine.FrazilLarge
open Refine.Frazil (squares ceilDiv)
open Refine.Frazil.Counters

theorem spread_small (a : ℕ) : spreadOf a ≤ squares 19 := by
  unfold spreadOf
  split <;> decide +kernel
/-- **Chains.** The chains of `frazil-large` are the same under each larger cap. -/
theorem noiseChain_same (a h k : ℕ) : noiseChain a h = chainUnder (19 + k) (ceilDiv (spreadOf a) (17424 * h)) :=
  chainTo_same (ceilDiv_small _ (spread_small a)) k
end Refine.FrazilLarge
