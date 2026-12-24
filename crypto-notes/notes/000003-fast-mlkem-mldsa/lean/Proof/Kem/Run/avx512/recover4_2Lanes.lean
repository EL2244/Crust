import Proof.Kem.Run.avx512.recover4_2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes recover4_2Lanes recover4_2.fn ((decrypt avx512 2 4).claim avx512)
end PQ.Kem.Run.avx512
