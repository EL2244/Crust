import Proof.Kem.Run.avx512.select2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes select2Lanes select2.fn (selectClaim 768)
end PQ.Kem.Run.avx512
