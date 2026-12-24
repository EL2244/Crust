import Sylvanite.Spec.Final.QClaims
import Sylvanite.Spec.Final.QuantumSim
import Sylvanite.Spec.Final.RedLeak
/-! Simulators for POPRF in the quantum random-oracle model under a change of leakage. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum

/-- The simulator that shows `f` of what `X` shows. -/
def QSim.mapLeak {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {M : Reg Q} {Leak Leak' : Type}
    (f : Leak → Leak') (X : QSim R R' M Leak) : QSim R R' M Leak' :=
  { X with
    call := fun
      | .inl q, s => X.call (.inl q) s
      | .inr q, s => Prod.map (q.relabel f) id <$> X.call (.inr q) s
    call_local := fun
      | .inl q, s, K => X.call_local (.inl q) s K
      | .inr q, s, K => (X.call_local (.inr q) s K).map _ }

end Sylvanite.Final
