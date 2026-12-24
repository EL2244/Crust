import Proof.Kem.Run.avx2.row_inverse3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes row_inverse3KeptLanes row_inverse3.fn ((rowFirst avx2 3 true).claim avx2)
end PQ.Kem.Run.avx2
