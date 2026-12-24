import Sylvanite.Spec.Reductions
/-!
An experiment `after` that follows KeyGen and uses the key only through its symbols, under a simulated key proof.
-/
open Matrix ENNReal
namespace Sylvanite.Suite
open Params
variable (S : Suite)

/-- Everything a reduction needs besides its challenge. -/
structure Play where
  after : S.Pub → S.Logs → S.Sym Bool
  X : S.pk.Sim
  Z : PMF X.Z
  resample : S.P.MatA → PMF S.H.RA
  DL : PMF S.Logs

variable {S}

/-- Publishes `(A, mat)` with a simulated `π_pk`, then plays. -/
noncomputable def Play.play (C : S.Play) (A : S.P.MatA) (mat : S.P.PubMat) : S.Sym Bool := do
  let L₀ ← Comp.coin C.DL
  let seed ← Comp.coin (PMF.uniformOfFintype S.H.Seed)
  let raw ← Comp.coin (C.resample A)
  let pk : PubKey S.H := ⟨seed, mat⟩
  let ρ ← Comp.coin C.X.Dchal
  let z ← Comp.coin C.Z
  let (oπ, Lpk) ← Comp.coin (C.X.sim pk A ρ z L₀.2.2)
  let some π := oπ | pure false
  let (kid, L) ← S.onLogs (hash (.kid pk π)) (⟨.expA seed, raw⟩ :: L₀.1, L₀.2.1, Lpk)
  C.after ⟨pk, π, kid, A⟩ L

/-- The same with the symbols of key `k`. -/
noncomputable def Play.playKey (C : S.Play) (k : S.P.Blk → S.P.F) (A : S.P.MatA)
    (mat : S.P.PubMat) : PMF Bool :=
  (C.play A mat).eval fun q => S.P.chi (S.P.tagKey k q.1 + q.2)

end Sylvanite.Suite
