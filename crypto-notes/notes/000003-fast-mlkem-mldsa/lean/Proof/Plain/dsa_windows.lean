import Gen.Code.dsa_windows
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem dsa_windows.plain : ∀ i ∈ dsa_windows.code, Plain i := plain_check dsa_windows
end PQ.Code
