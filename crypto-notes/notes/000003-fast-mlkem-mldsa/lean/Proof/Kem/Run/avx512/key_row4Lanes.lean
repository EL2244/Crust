import Proof.Kem.Run.avx512.key_row4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes key_row4Lanes key_row4.fn ((keyRow avx512 4).claim avx512)
end PQ.Kem.Run.avx512
