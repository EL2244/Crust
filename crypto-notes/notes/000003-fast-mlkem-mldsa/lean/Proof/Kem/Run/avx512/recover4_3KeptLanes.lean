import Proof.Kem.Run.avx512.recover4_3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes recover4_3KeptLanes recover4_3.fn ((decrypt avx512 3 4 true).claim avx512)
end PQ.Kem.Run.avx512
