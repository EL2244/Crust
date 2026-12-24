import Proof.Kem.Run.avx512y.row_inverse2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes row_inverse2Lanes row_inverse2.fn ((rowFirst avx512y 2).claim avx512y)
end PQ.Kem.Run.avx512y
