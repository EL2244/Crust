import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Spec.Final.Defined
/-! The claims of Spec/Final/Defined.lean on the real parties, in the permutation model. -/
namespace Sylvanite.Final
open Model Scheme

structure DefinedP {Leak : Type} (l : ℕ) (Γ : Play Rpm Leak)
    (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (k : Numbers) (ok : Bytes → List Bytes → Prop)
    (f t : ℕ) : Prop where
  real : ∀ (A : Rpm.Adv Srv _ Unit) n N T, AtServersP l A n N → n.work ≤ T →
    Γ.servers (S.failing ok A) ≤ failBound f t n T + slack N
  popriv1 : ∀ A n N T, WithinP l A Pop1.calls (fun _ => []) n N → n.work ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (transEach false) A ()))
      (Γ.servers (Prod.fst <$> wrap (transEach true) A ())) ≤
      2 * k.client n.session T + 2 * failBound f t n T + 2 * slack N

end Sylvanite.Final
