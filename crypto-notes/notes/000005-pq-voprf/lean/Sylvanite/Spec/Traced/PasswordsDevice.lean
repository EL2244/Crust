import Sylvanite.TCB.Traces.PasswordsReady
/-! The cell that holds the decoy secret. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
/-- A cell whose content is secret. Its state is the content, which `read` returns, and a public rest. Its calls depend on
the rest, on whether the cell is filled and on lengths, and they declassify nothing. -/
structure Drawer where
  Rest : Type
  inst : vault.Cell (Rest × Option Bytes)
  d : (Rest × Option Bytes → Trace) × (Rest × Option Bytes → Option Bytes → Trace) × Unit
  sd : (Rest × Option Bytes → Sim (Res (Option Bytes) × Rest × Option Bytes)) ×
    (Rest × Option Bytes → Option Bytes → Sim (Res Unit × Rest × Option Bytes)) × Unit
  holds : ∀ s x s', inst.read s = .ok (.Ok x, s') → x = s.2
  read : ∀ s s', RProd Eq (ROpt (RVec Top)) s s' →
    F (RProd (RRes (ROpt (RVec Top)) Eq) (RProd Eq (ROpt (RVec Top)))) (inst.read s) (d.1 s) (sd.1 s')
  write : ∀ s s' x x', RProd Eq (ROpt (RVec Top)) s s' → ROpt (RVec Top) x x' →
    F (RProd Eq (RProd Eq (ROpt (RVec Top)))) (inst.write s x) (d.2.1 s x) (sd.2.1 s' x')
  quiet : ∀ s x, pubs (d.1 s) = [] ∧ pubs (d.2.1 s x) = []

abbrev Drawer.Self (k : Drawer) := k.Rest × Option Bytes

end Sylvanite.Leak.Pw
