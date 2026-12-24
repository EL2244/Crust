import Nilas.Proof.UTop
import Nilas.Proof.UStarts
import Nilas.Proof.UMerges
import Nilas.Proof.UDefersEnd
import Nilas.Proof.UHandsAll
import Nilas.Proof.UCloses
import Nilas.Proof.UCounts
import Nilas.Proof.URows
import Nilas.Proof.UQuantum
/-! # Theorem B with `U` on MLWE-G alone, from all steps -/
namespace Nilas.U
theorem bound_all : Bound := bound_of starts merges defers hands closes counts
theorem boundRules_all : BoundRules := boundRules_of starts merges defers hands closes passes
end Nilas.U
