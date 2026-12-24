import Proof.Kem.Run.avx512y.unpack11
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes unpack11Lanes unpack11.fn ((expandFirst 11).claim avx512y)
end PQ.Kem.Run.avx512y
