import Proof.Kem.Run.avx512y.bytes3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes bytes3Lanes bytes3.fn ((noiseBytes 3 3).claim avx512y)
end PQ.Kem.Run.avx512y
