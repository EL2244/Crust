import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
import Sylvanite.Proof.Math.Protocol.Bytes.FactsInstance
/-!
The suite whose client prover never restarts: it hands out what it shows, with the proof if there
is one. One start of a client of this suite is one attempt of Blind with its leakage.
-/
namespace Sylvanite
open Nizk

namespace Proofs
variable {P : Params} {H : Hashes P} {N : Proofs P H} (L : N.Shows)
  (s : Sampler (Words × Option N.CCl)) (D : PMF N.CCl)

/-- The rejection pattern, and independent coins. -/
noncomputable def plusCoins : PMF (Words × N.CCl) :=
  (s.dist.map Prod.fst).bind fun l => D.map (l, ·)

def plusProve (st : ClSt H) (K : P.FullKey) (w : P.ClWit) (m : N.cl.Mask) (r : Words × N.CCl) :
    Comp N.cl.Q N.cl.R (Option (Words × Option N.cl.Proof)) :=
  (fun o => some (r.1 ++ o.1, o.2)) <$> L.proveCl st K w m r.2

/-- `s` reads the coins with their pattern, and `D` is the ideal law of the coins. -/
noncomputable def plus : Proofs P H :=
  { N with
    cl :=
      { Q := N.cl.Q, R := N.cl.R, Mask := N.cl.Mask, Proof := Words × Option N.cl.Proof
        decP := Classical.decEq _
        prove := fun st K w m => Comp.coin (plusCoins s D) >>= plusProve L st K w m
        verify := fun st K π => π.2.elim (pure false) (N.cl.verify st K) }
    CCl := Words × N.CCl
    proveCl := plusProve L
    coinsCl := s.bind fun o => .pure (o.2.map (o.1, ·)) }

end Proofs

/-- `vec` with its pattern, read through `f`. -/
def Sampler.vecL {α : Type} (q bits n : ℕ) (f : (Fin n → ZMod q) → α) : Sampler (Words × Option α) :=
  (Sampler.manyL (Sampler.uniformL q bits) n).bind fun o =>
    .pure (o.1, o.2.map fun l => f (Sampler.toVec q n l))

namespace Consts
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

/-- The coins of the two provers, with their patterns. -/
noncomputable def patCl : Sampler (Words × Option (proofs C.hashes c k).CCl) :=
  Sampler.vecL P.q c.bits c.nCoins c.coinsOf
noncomputable def patPk : Sampler (Words × Option (proofs C.hashes c k).CPk) :=
  Sampler.vecL P.q k.bits k.nCoins k.coinsOf

noncomputable def proofsPlus : Proofs P C.hashes :=
  Proofs.plus (shows C.hashes c k) (C.patCl c k) (C.coinsCl c k)
noncomputable abbrev fullPlus : Suite := C.suite (C.proofsPlus c k)
noncomputable abbrev seededPlus : Seeding (C.fullPlus c k) := C.seeding (C.proofsPlus c k)

end Consts
end Sylvanite
