import Proof.Kem.Run.avx512y.compress10
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes compress10Lanes compress10.fn ((compressU 10).claim avx512y)
end PQ.Kem.Run.avx512y
