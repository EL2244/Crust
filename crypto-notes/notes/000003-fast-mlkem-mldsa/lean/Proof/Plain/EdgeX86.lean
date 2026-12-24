import Gen.Code.EdgeX86
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem edge_avx512.plain : ∀ i ∈ edge_avx512.code, Plain i := plain_check edge_avx512
theorem edge_x86.plain : ∀ i ∈ edge_x86.code, Plain i := plain_check edge_x86
end PQ.Code
