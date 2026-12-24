import Proof.Kem.Run.avx512y.compress5
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes compress5Lanes compress5.fn ((compressV 5).claim avx512y)
end PQ.Kem.Run.avx512y
