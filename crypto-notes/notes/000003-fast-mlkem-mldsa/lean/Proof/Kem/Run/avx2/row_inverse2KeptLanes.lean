import Proof.Kem.Run.avx2.row_inverse2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes row_inverse2KeptLanes row_inverse2.fn ((rowFirst avx2 2 true).claim avx2)
end PQ.Kem.Run.avx2
