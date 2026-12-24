import Proof.Kem.Run.avx2.compress5
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes compress5Lanes compress5.fn ((compressV 5).claim avx2)
end PQ.Kem.Run.avx2
