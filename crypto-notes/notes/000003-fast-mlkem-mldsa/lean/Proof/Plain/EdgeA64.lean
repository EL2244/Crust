import Gen.Code.EdgeA64
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem edge_a64.plain : ∀ i ∈ edge_a64.code, Plain i := plain_check edge_a64
end PQ.Code
