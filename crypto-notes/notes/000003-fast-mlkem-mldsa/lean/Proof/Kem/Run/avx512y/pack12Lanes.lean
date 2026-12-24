import Proof.Kem.Run.avx512y.pack12
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes pack12Lanes pack12.fn ((pack12 avx512y).claim avx512y)
end PQ.Kem.Run.avx512y
