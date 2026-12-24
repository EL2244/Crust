import Proof.Kem.Run.avx2.compress4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes compress4Lanes compress4.fn ((compressV 4).claim avx2)
end PQ.Kem.Run.avx2
