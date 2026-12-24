import Proof.Kem.Run.avx512y.compress11
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes compress11Lanes compress11.fn ((compressU 11).claim avx512y)
end PQ.Kem.Run.avx512y
