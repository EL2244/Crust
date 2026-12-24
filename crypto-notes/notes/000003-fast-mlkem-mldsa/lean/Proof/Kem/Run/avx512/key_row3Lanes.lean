import Proof.Kem.Run.avx512.key_row3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes key_row3Lanes key_row3.fn ((keyRow avx512 3).claim avx512)
end PQ.Kem.Run.avx512
