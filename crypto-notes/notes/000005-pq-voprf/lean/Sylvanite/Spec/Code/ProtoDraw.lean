import Sylvanite.Spec.Code.ProtoDefs
import Sylvanite.Spec.Lemmas.Code.Sponge
import Sylvanite.Spec.Math.Protocol.Bytes.EncodeInj
import Sylvanite.Spec.Lemmas.Eqns.Spec.Concrete
/-! keygen.rs: the matrix that a seed expands to, and the seed of `A` in the attempt with seed `σ`. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {P : Params} {C : Consts P}
/-- The matrix that `ρ` expands to. -/
noncomputable def expandA (C : Consts P) (ρ : Digest) : Option P.MatA :=
  C.toA fun ij => C.strm hashFn 0x10 ρ (ij.1 * P.n + ij.2)

/-- The seed of `A` in the attempt with seed `σ`. -/
def rhoOf (C : Consts P) (σ : Digest) : Digest := hash hashFn (tg C.id 6 0) (List.ofFn σ)

end Sylvanite.Impl
