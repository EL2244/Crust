import Proof.Kem.Run.avx2.row_inverse4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes row_inverse4KeptLanes row_inverse4.fn ((rowFirst avx2 4 true).claim avx2)
end PQ.Kem.Run.avx2
