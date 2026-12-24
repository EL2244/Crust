import Sylvanite.TCB.Traces.PasswordsLimit
/-!
Ledgers for the bound on refused answers (code/pw/src/limit.rs): their traces `d` and simulators `sd`. The ledger, the
rate and the time are public.
-/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
structure Ledger where
  Self : Type
  inst : limit.Ledger Self
  d : (Self → Usize → Trace) × (Self → Usize → U64 → Trace) × Unit
  sd : (Self → Usize → Sim (Res U64 × Self)) × (Self → Usize → U64 → Sim (Res Unit × Self)) × Unit
  read : ∀ s s' i i', s = s' → i = i' → F Eq (inst.read s i) (d.1 s i) (sd.1 s' i')
  write : ∀ s s' i i' x x', s = s' → i = i' → x = x' → F Eq (inst.write s i x) (d.2.1 s i x) (sd.2.1 s' i' x')
  quiet : ∀ s i x, pubs (d.1 s i) = [] ∧ pubs (d.2.1 s i x) = []

end Sylvanite.Leak.Pw
