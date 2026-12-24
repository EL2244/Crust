import Proof.Kem.Run.avx512.pack12
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes pack12Lanes pack12.fn ((pack12 avx512).claim avx512)
end PQ.Kem.Run.avx512
