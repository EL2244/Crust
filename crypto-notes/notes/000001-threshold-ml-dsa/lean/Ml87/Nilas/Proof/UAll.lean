import Ml87.Nilas.Proof.UTop
import Ml87.Nilas.Proof.UStarts
import Ml87.Nilas.Proof.UMerges
import Ml87.Nilas.Proof.UDefersEnd
import Ml87.Nilas.Proof.UHandsAll
import Ml87.Nilas.Proof.UCloses
import Ml87.Nilas.Proof.UCounts
import Ml87.Nilas.Proof.URows
import Ml87.Nilas.Proof.UQuantum
-- A copy of `Nilas.Proof.UAll` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Theorem B with `U` on MLWE-G alone, from all steps -/
namespace Nilas.U
theorem bound_all : Bound := bound_of starts merges defers hands closes counts
theorem boundRules_all : BoundRules := boundRules_of starts merges defers hands closes passes
end Nilas.U
