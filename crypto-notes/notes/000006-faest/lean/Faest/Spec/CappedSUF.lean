import Faest.Spec.Capped
import Faest.Spec.SUF
/-! # Strong unforgeability with an inverter that tests few keys -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- The keys that `sufInverterCapped` tests. -/
def sufTestedCapped (A : C.Forger) (pk : PK C.P) : Prog C.SprSig (List C.Key) := do
  let ((_, σ, _), st, _, iv, lv) ← C.sufRun A pk
  let d : C.Key := σ.d.setWidth _
  let labels := C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c (C.streams iv lv))
  let ms := ⟨iv, labels.map (· ^^^ d)⟩ :: st.recs.map (·.masks)
  pure (d :: C.candidatesCapped st.log ms)

def sufInverterCapped (A : C.Forger) (pk : PK C.P) : Prog Sig.empty C.Key :=
  (((C.sufTestedCapped A pk).lift C.sprAnswer).simulate lazyRO []).bind fun r =>
    .pure ((r.1.find? (C.validKey pk)).getD (.allOnes _))

noncomputable def sufBoundCapped (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η : Rat) : Rat :=
  let h := C.qhatS q qs
  C.advTree η (C.sufTreeAdv A)
    + (1 + η) * (C.advOW (C.sufInverterCapped A) + C.epsMult qs + C.advSPR (C.sprAdv A)
      + (if C.P.em then C.advInj (C.sufInjAdv A)
         else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1))
      + C.epsSnd h + C.epsSim (C.qhat q qs) qs + C.epsCol h)

/-- The same with the multi-user assumption A2 in the place of A2*. -/
noncomputable def sufBoundMUCapped (A : C.Forger) (q : Tag → Nat) (qs : Nat) (η : Rat) : Rat :=
  let h := C.qhatS q qs
  (1 + η) ^ C.nh * (C.advOW (C.sufInverterCapped A) + C.epsMult qs + C.advSPR (C.sprAdv A)
      + (if C.P.em then C.advInj (C.sufInjAdv A)
         else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1))
      + C.epsSnd h + C.epsSim (C.qhat q qs) qs + C.epsCol h
      + sumTo C.nh fun l => C.advMU η (C.muAdv (C.sufTreeAdv A) l))

end Ctx
end Faest
