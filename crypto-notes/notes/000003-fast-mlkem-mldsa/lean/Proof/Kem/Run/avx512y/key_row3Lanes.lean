import Proof.Kem.Run.avx512y.key_row3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes key_row3Lanes key_row3.fn ((keyRow avx512y 3).claim avx512y)
end PQ.Kem.Run.avx512y
