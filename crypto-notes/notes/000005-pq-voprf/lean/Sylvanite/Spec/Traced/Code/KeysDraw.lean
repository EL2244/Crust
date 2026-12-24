import Sylvanite.TCB.Traces.Decl
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Spec.Code.ProtoGames
import Sylvanite.Spec.Code.ApiDefs
import Sylvanite.Spec.Code.ProtoKeys
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
/-! What drawing a key declassifies. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Params Hash Words Classical
open Leak (upTo)
open Leak.Of.sylvanite_core
/-- The streams of the entries of `A`. -/
def _root_.Sylvanite.Impl.Env.raw (E : Env) (ρ : Digest) : E.C.hashes.RA :=
  fun ij => E.C.strm hashFn 0x10 ρ (ij.1 * E.P.n + ij.2)

/-- What drawing the key with seed `σ` shows. -/
noncomputable def drawShown (E : Env) (σ : Digest) : Words :=
  Leak.seedShown E.C (rhoOf E.C σ) (E.raw (rhoOf E.C σ)) ++
    (expandA E.C (rhoOf E.C σ)).elim [] fun A => Leak.bodyShown E.C ((E.C.keyCoins (E.C.keyTape hashFn σ)).pub A)

end Sylvanite.LeakCode
