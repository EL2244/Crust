import Sylvanite.Spec.Seeded
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
/-!
The simulator that answers the two-level key id as one random oracle on (key, proof), using the recorded digests of
keys and proofs.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy

namespace Seeding
open Suite
variable {S : Suite} (Z : Seeding S)

/-- The simulator's tables: direct queries to the unused typed key id, and the extra queries. -/
abbrev Tab := Log S.HQ S.HR × Log Z.XQ Z.XR

variable {Z}
/-- `(d, d')` are the recorded digests of `pk` and `π`. -/
def Pre (X : Log Z.XQ Z.XR) (d d' : Z.Sd) (a : PubKey S.H × S.pk.Proof) : Prop :=
  X.get (.kid1 a.1) = some d ∧ X.get (.kid2 a.2) = some d'

open Classical in
noncomputable def find (X : Log Z.XQ Z.XR) (d d' : Z.Sd) : Option (PubKey S.H × S.pk.Proof) :=
  if h : ∃ a, Pre X d d' a then some h.choose else none

/-- Answers from the simulator's own table. -/
noncomputable def own (q : Z.XQ) (t : Z.Tab) : S.M (Z.XR q × Z.Tab) :=
  (fun o => (o.1, t.1, o.2)) <$> coin (ro (unif Z.XR) q t.2)

noncomputable def raiseX : ∀ q : Z.XQ, Z.Tab → S.M (Z.XR q × Z.Tab)
  | .kid0 d d', t => match find t.2 d d' with
    | some a => (·, t) <$> hash (.kid a.1 a.2)
    | none => own (.kid0 d d') t
  | q, t => own q t

noncomputable def raiseB : ∀ q : S.Q, Z.Tab → S.M (S.R q × Z.Tab)
  | .inl (.kid pk π), t =>
    (fun o => (o.1, o.2, t.2)) <$> coin (ro (unif S.HR) (.kid pk π) t.1)
  | q, t => (·, t) <$> ask q

/-- Records the digests of a key and its proof. -/
noncomputable def reg (pk : PubKey S.H) (π : S.pk.Proof) (t : Z.Tab) : S.M Z.Tab := do
  let o ← own (.kid1 pk) t
  Prod.snd <$> own (.kid2 π) o.2

end Seeding
end Sylvanite
