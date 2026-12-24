import Proof.Kem.Run.avx512y.row_inverse4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes row_inverse4Lanes row_inverse4.fn ((rowFirst avx512y 4).claim avx512y)
end PQ.Kem.Run.avx512y
