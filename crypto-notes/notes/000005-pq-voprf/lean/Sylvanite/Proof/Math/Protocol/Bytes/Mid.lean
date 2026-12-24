import Sylvanite.Spec.Seeded
import Sylvanite.Proof.Math.Privacy.Defs
/-! The games with the two-level key id and ideal coins. -/
namespace Sylvanite.Seeding
open Suite
variable {S : Suite} (Z : Seeding S)

open Classical in
noncomputable def midOmuGame (A : Z.OmuAdv) : Z.M Bool := do
  let some sk ← Z.lift S.keyGen | pure false
  let (fg, n) ← (A sk.pk sk.π).sim (Z.omuOracle sk) fun _ => 0
  if S.OneMore n fg then
    Z.lift (allC (fg.2.map fun io => (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1))
  else pure false

noncomputable def midClient : ∀ q : S.CQ, List (Option S.ClientState) →
    Z.M (S.CR q × List (Option S.ClientState))
  | .start pk π tag inputs, s => do
    let some ck ← Z.lift (S.checkKey pk π) | pure ((0, none), s ++ [none])
    let r ← Z.lift (S.blindN ck tag inputs)
    pure ((r.1, r.2.map Prod.fst), s ++ [r.2.map Prod.snd])
  | q, s => Z.client q s

noncomputable def midClientOracle : ∀ q : S.CQ ⊕ Z.XQ, List (Option S.ClientState) →
    Z.M (SumR S.CR Z.XR q × List (Option S.ClientState))
  | .inl q, s => Z.midClient q s
  | .inr q, s => (·, s) <$> extra q

noncomputable def midClients {α} (env : Comp (S.CQ ⊕ Z.XQ) (SumR S.CR Z.XR) α) : PMF α :=
  ((env.sim Z.midClientOracle []).run Z.rom Z.noLogs).map fun o => o.1.1

end Sylvanite.Seeding
