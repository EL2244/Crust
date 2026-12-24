import Sylvanite.TCB.Traces.Schemes
/-! The library's schemes, with its SHAKE256, and the public parts of their objects. -/
open sylvanite_core sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Plain
abbrev inst := scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator
noncomputable def traces :=
  Of.sylvanite_core.scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.tr Of.shake.tr
noncomputable def sims :=
  Of.sylvanite_core.scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.sim Of.shake.tr Of.shake.sim
abbrev Key := api.PublicKey
abbrev State := api.Session
abbrev Secret := api.Server
abbrev Eval := api.Evaluator
def key := shapePublic
def state := shapeSession
def secret := viewServer
def eval := shapeEvaluator
end Plain

/-- Assumed of the host's generator: its state is secret, and a call shows whether it failed. -/
structure Rand where
  Self : Type
  inst : error.Rand Self
  d : (Self → Usize → Trace) × Unit
  sd : (Self → Usize → Sim (Option (alloc.vec.Vec U8) × Self)) × Unit
  draw : ∀ r r' n n', n = n' → F (RProd (ROpt (RVec Top)) Top) (inst.draw r n) (d.1 r n) (sd.1 r' n')
  marks : ∀ r n x, inst.draw r n = .ok x → pubs (d.1 r n) = [[x.1.isSome.toNat]]

end Sylvanite.Leak
