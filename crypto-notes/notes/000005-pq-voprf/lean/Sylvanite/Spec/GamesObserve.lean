import Sylvanite.Spec.Games
/-!
Helpers for the POPRF game with honest sessions in view: `dummyAttempt`, an attempt of Blind with a dummy in every
slot, and `dummyBlind`, which retries it.
-/
open ENNReal
namespace Sylvanite.Suite
variable (S : Suite)

open Classical in
/-- An attempt of Blind with a dummy in every slot. It also returns the slot values. -/
noncomputable def dummyAttempt (ck : S.ClientKey) (tag : S.H.Tag) (h : Fin S.P.e → S.P.F) :
    Comp S.cl.Q S.cl.R (Option (S.Request × (S.P.Slot → S.P.F))) := do
  let some c ← Comp.coin (S.encCoins h fun _ => none) | pure none
  let ct := c.ct ck.K
  let some π ← S.cl.prove ⟨ck.kid, tag, h, ct⟩ ck.K c.wit c.mask | pure none
  if c.wit.Short ck.K h ct then pure (some (⟨ct, π⟩, S.P.slots c.w)) else pure none

noncomputable def dummyBlind (ck : S.ClientKey) (tag : S.H.Tag) :
    S.M (ℕ × Option (S.Request × (S.P.Slot → S.P.F))) := do
  let some h := S.H.toH (← hash (.ht ck.kid tag)) | pure (0, none)
  liftCl (retryN (S.dummyAttempt ck tag h) S.P.blindTries)

end Sylvanite.Suite
