import Proof.Kem.Run.avx2.compress10
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes compress10Lanes compress10.fn ((compressU 10).claim avx2)
end PQ.Kem.Run.avx2
