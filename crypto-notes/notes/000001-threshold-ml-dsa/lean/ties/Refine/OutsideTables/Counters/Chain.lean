import Refine.Frazil.Counters.Chain
import Refine.OutsideTables.Statement.Hand
/-! # The chain of the noise for outside signers is found under the cap of the search -/
namespace Refine.OutsideTables
open Refine.Frazil (ceilDiv spreadOf)
open Refine.Frazil.Counters

/-- **Chains.** The chains of the helpers' noise are the same under each larger cap. -/
theorem chainOf_same (k : ℕ) : ∀ p a, chainOf p a = chainUnder (19 + k) (ceilDiv (spreadOf p.inner a) (17424 * (makers p a - p.h.val))) :=
  fun p a => chainTo_same (ceilDiv_small _ (spread_small p.inner a)) k
end Refine.OutsideTables
