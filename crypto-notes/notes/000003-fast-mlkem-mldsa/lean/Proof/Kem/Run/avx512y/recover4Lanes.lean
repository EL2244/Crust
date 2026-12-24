import Proof.Kem.Run.avx512y.recover4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes recover4Lanes recover4.fn ((recover 4).claim avx512y)
end PQ.Kem.Run.avx512y
