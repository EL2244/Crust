import Sylvanite.Spec.Sponge.Model
import Sylvanite.Spec.Lemmas.Math.Sponge.Pad
import Sylvanite.Spec.Lemmas.Math.Sponge.Keccak
/-! SHAKE256 with 136 bytes of output as a `Sponge`, and Keccak-f[1600] as a permutation. -/
namespace Sylvanite.Shake

def sponge : Sponge (List Byte) Block Cap where
  xor a b i := a i ^^^ b i
  xor_xor a b := funext fun i => by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  iv := (fun _ => 0, fun _ => 0)
  pad := pad
  pad_ne := pad_ne
  unpad := unpad
  unpad_iff := unpad_iff

noncomputable def keccakPerm : Equiv.Perm State := .ofBijective keccak keccak_bijective

end Sylvanite.Shake
