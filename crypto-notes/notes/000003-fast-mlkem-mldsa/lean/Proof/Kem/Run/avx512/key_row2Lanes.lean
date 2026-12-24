import Proof.Kem.Run.avx512.key_row2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes key_row2Lanes key_row2.fn ((keyRow avx512 2).claim avx512)
end PQ.Kem.Run.avx512
