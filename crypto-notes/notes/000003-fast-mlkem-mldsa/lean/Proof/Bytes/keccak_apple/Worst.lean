import Proof.Bytes.Sound
import Gen.Code.KeccakApple
import Gen.Image.keccak_apple
namespace PQ.Bytes.keccak_apple
open Isa.Link PQ.Code PQ.Image.keccak_apple
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_apple (object keccak_apple) observer 512 3)
end PQ.Bytes.keccak_apple
