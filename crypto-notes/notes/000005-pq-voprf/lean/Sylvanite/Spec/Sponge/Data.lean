import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Spec.Final.Data
/-! The claims in the permutation model, with the parameters of Spec/Final/Data.lean. -/
namespace Sylvanite.Final.Data
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N)
  [Nonempty (Fin (C.suite N).P.m)] {Leak : Type} (l : ℕ) (f : ℕ → Leak) (Γ : Play Rpm Leak)
  (k : Numbers)

def SecureP : Prop :=
  Final.SecureP (Z := C.suite N) l Γ (D.spec.mapLeak f) (D.sim.mapLeak f) (D.last.mapLeak f)
    ((D.spec.simulator D.last D.sim (M := Rom)).mapLeak f)
    (D.setup fun _ _ => pure (emptyTag, [])) (D.red.own.seeing f) k

def VerifiableP : Prop := Final.VerifiableP l Γ (D.spec.mapLeak f) (D.sim.mapLeak f) k

end Sylvanite.Final.Data
