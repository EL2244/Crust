import Proof.Kem.Run.avx512y.unpack10
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes unpack10Lanes unpack10.fn ((expandFirst 10).claim avx512y)
end PQ.Kem.Run.avx512y
