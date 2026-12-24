import Proof.Kem.Run.avx2.recover4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes recover4Lanes recover4.fn ((recover 4).claim avx2)
end PQ.Kem.Run.avx2
