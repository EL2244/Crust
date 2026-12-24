import Proof.Kem.Run.avx2.compress11
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes compress11Lanes compress11.fn ((compressU 11).claim avx2)
end PQ.Kem.Run.avx2
