import Sylvanite.Spec.Code.Final.Claims
import Sylvanite.Spec.Code.HashPerm
import Sylvanite.Spec.Sponge.Data
import Sylvanite.Spec.Lemmas.Math.Final.ClientLim
/-! The API over a random permutation in place of Keccak-f[1600]. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8) (twice : Bool)

/-- The games of the API, src/sponge.rs included, when `π` answers its calls of Keccak-f and is
uniformly random. -/
noncomputable def permPlay : Play Rpm (Option Bool) :=
  Shake.sponge.play (fun π => api D id twice (Hashing.perm π)) D.good

/-- The library plays the games as the code in `permPlay` does at Keccak-f. -/
def ShipsKeccak : Prop :=
  (api D id twice Hashing.shake).play D.good (Shake.sponge.under Shake.keccakPerm) =
    (api D id twice (Hashing.perm Shake.keccakPerm)).play D.good
      (Shake.sponge.under Shake.keccakPerm)

end Sylvanite.Impl.Code
