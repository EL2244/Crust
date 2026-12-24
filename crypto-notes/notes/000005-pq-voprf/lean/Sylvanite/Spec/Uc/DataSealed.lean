import Sylvanite.Spec.Uc.Data
import Sylvanite.Spec.Uc.Sealed
import Sylvanite.Spec.Uc.Frugal
import Sylvanite.Spec.Uc.JkxSim
/-!
The simulation claim with authenticated responses for a Sylvanite suite, with the simulator and the reduction filled
in. Also the bounds on the calls of the simulators, with the condition that servers release no public key but their own.
-/
open ENNReal

namespace Sylvanite.Final.Data
open Bridge Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {Leak : Type} (f : ℕ → Leak)
  (real : ∀ {free}, ℕ∞ → Uc.Env Rom free Leak Bool → ℝ≥0∞) (n : Numbers)

/-- With authenticated responses, up to a chosen number of exceptions. -/
def SimulatesSealed : Prop := ∀ free, (∀ b, free b → Uc.Untouched C b) →
  Uc.SimulatesSealed (Z := C.suite _) (free := free) real (D.spec.mapLeak f) (D.ucSim.mapLeak f)
    (D.setup fun _ _ => pure (emptyTag, [])) (D.ucRed f) n

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
/-- The calls of the simulator are bounded, and so are those of the simulator for Fig. 3 of JKX18 that is built from it.
Servers release no public key but their own. -/
def Frugal : Prop :=
  (D.ucSim.mapLeak f).Cheap (Uc.outside C) (2 ^ 31)
    (Uc.SimQ.cost (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67) ∧
  (∀ tag len, (Uc.Jkx.simulator (D.spec.mapLeak f) (D.ucSim.mapLeak f) false ⊤ tag len).Cheap (Uc.outside C) (2 ^ 31) (2 ^ 42)) ∧
  Uc.KeepsKey @real

end Sylvanite.Final.Data
