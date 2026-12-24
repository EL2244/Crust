import Sylvanite.Spec.Traced.PasswordsLimit
import Sylvanite.Proof.Leak.PasswordsHost
import Meta.Decl
import Meta.Instrument
import Sylvanite.Proof.Leak.TokensOprf
import Sylvanite.Proof.Leak.Bridge
import Sylvanite.Gen.Pw.Limit
/-! The last steps under the bound on refused answers (code/pw/src/limit.rs). The ledger, the rate and the time are public. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
declass 32 limit.enrolled limit.verified

noncomputable def Ledger.memory : Ledger where
  Self := Usize → U64
  inst := ⟨fun s i => .ok (.Ok (s i), s), fun s i x => .ok (.Ok (), Function.update s i x)⟩
  d := (fun _ _ => [], fun _ _ _ => [], ())
  sd := (fun s i => .prim (.ok (.Ok (s i), s)) [], fun s i x => .prim (.ok (.Ok (), Function.update s i x)) [], ())
  read _ _ _ _ e e' := by subst e e'; exact same _
  write _ _ _ _ _ _ e1 e2 e3 := by subst e1 e2 e3; exact same _
  quiet _ _ _ := ⟨rfl, rfl⟩

sim_theorem limit_enrolled : ∀ (p : Host) (g : Ledger), Simulates (X := p.Self × limit.Limit g.Self × harden.Waiting p.State × Slice U8 × Slice U8)
  (fun (h, l, w, s, resp) => (l, waiting p w, lenS s, resp))
  (fun (h, l, w, s, resp) => limit.enrolled p.inst g.inst h l w s resp)
  (fun (h, l, w, s, resp) => Of.sylvanite_pw.limit.enrolled.tr Of.shake.tr p.inst p.d g.inst g.d h l w s resp)
  (fun (h, l, w, s, resp) => Of.sylvanite_pw.limit.enrolled.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd h l w s resp)
sim_theorem limit_verified : ∀ (p : Host) (g : Ledger), Simulates (X := p.Self × limit.Limit g.Self × harden.Waiting p.State × Bool × Slice U8)
  (fun (h, l, w, stale, resp) => (l, waiting p w, stale, resp))
  (fun (h, l, w, stale, resp) => limit.verified p.inst g.inst h l w stale resp)
  (fun (h, l, w, stale, resp) => Of.sylvanite_pw.limit.verified.tr Of.shake.tr p.inst p.d g.inst g.d h l w stale resp)
  (fun (h, l, w, stale, resp) => Of.sylvanite_pw.limit.verified.sim Of.shake.tr Of.shake.sim p.inst p.d p.sd g.inst g.d g.sd h l w stale resp)
end Sylvanite.Leak.Pw
