import Proof.Bytes.Sound
import Gen.Code.KeccakZen
import Gen.Image.keccak_zen
namespace PQ.Bytes.keccak_zen
open Isa.Link PQ.Code PQ.Image.keccak_zen
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_zen (object keccak_zen) observer 512 3)
end PQ.Bytes.keccak_zen
