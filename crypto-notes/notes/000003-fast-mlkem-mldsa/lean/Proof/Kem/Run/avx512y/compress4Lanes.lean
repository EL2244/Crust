import Proof.Kem.Run.avx512y.compress4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes compress4Lanes compress4.fn ((compressV 4).claim avx512y)
end PQ.Kem.Run.avx512y
