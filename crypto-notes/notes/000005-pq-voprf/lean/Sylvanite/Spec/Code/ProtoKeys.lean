import Sylvanite.Spec.Code.ProtoDraw
import Sylvanite.Spec.Code.ProtoSpec
import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsVal
/-!
keygen.rs: the key coins and the public key of an attempt as functions of its seed `σ` (and of the matrix `A`), and
`sigmaOf`, the seed of attempt `a`.
-/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
open Seeding hiding lift

namespace Env
variable (E : Env)

noncomputable def coinsOf (σ : Digest) : E.P.KeyCoins := E.C.keyCoins (E.C.keyTape hashFn σ)
noncomputable def pkOf (σ : Digest) (A : E.P.MatA) : PubKey E.C.hashes :=
  ⟨rhoOf E.C σ, (E.coinsOf σ).pub A⟩

def sigmaOf (seed : Digest) (a : ℕ) : Digest :=
  hash hashFn (tg E.C.id 5 a) (List.ofFn seed ++ List.ofFn E.C.pd)

end Env
end Sylvanite.Impl
