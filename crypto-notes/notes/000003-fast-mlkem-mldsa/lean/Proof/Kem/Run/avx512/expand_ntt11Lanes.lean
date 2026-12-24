import Proof.Kem.Run.avx512.expand_ntt11
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes expand_ntt11Lanes expand_ntt11.fn ((expandNtt avx512 11).claim avx512)
end PQ.Kem.Run.avx512
