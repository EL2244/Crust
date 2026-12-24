import Proof.Kem.Run.avx512.unpack12
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes unpack12Lanes unpack12.fn ((unpack12).claim avx512)
end PQ.Kem.Run.avx512
