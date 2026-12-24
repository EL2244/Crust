import Proof.Kem.Run.avx512y.row_inverse3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes row_inverse3Lanes row_inverse3.fn ((rowFirst avx512y 3).claim avx512y)
end PQ.Kem.Run.avx512y
