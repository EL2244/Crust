import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineLeak
import Sylvanite.Proof.HeadlineLeakQLists
import Sylvanite.Proof.HeadlineQRed
import Sylvanite.Proof.Leak.Final.Suites
import Sylvanite.Proof.Leak.Final.Perm
import Sylvanite.Proof.Math.Sponge.ExtraSuites
import Sylvanite.Spec.Leak.QExtraRed
import Sylvanite.Proof.Math.Quantum.ListShort
import Sylvanite.Proof.Math.Sponge.QSecure
import Sylvanite.Proof.Leak.Final.QRedClaims
/-! Steps towards the claims of Challenge/Keccak.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Code Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

private theorem brief (cx P lo hi o) : Brief (completeP cx P lo hi (2 ^ 20) o) :=
  .completes (@completesIn .sponge ..) le_rfl (@completeIn_short .sponge _ _ _ _ _ _)

protected theorem _root_.Sylvanite.SuiteId.checks (s : SuiteId) (hv : s.verifiable) : s.P.nChk ≠ 0 ∧ (s.e = 39 ∨ s.e = 42) := by
  cases s <;> first | exact absurd hv (by decide) | decide

protected theorem _root_.Sylvanite.SuiteId.perm_traced (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (o : Code.Mode) (l : ℕ) (hl : 2 ^ 17 ≤ l) :
    let E := completeP cx s.P (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) o
    (RefinesTraced s.D o cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) ∧ ShipsTraced s.D cx.s.id o) ∧
    s.D.SecurePT E (2 ^ 20) l (tracedPermPlay s.D cx.s.id o) s.traced :=
  have m := @SuiteId.modes .sponge s _ e
  ⟨shipsTraced o m, s.securePT (@completesIn .sponge ..) (brief ..) hl (fun _ => perm_refines o m _) s.leakSpec⟩

protected theorem _root_.Sylvanite.SuiteId.perm_traced_verifiable (s : SuiteId) (hv : s.verifiable) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (o : Code.Mode) (l : ℕ) (hl : 2 ^ 17 ≤ l) :
    let E := completeP cx s.P (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) o
    s.D.VerifiablePT E (2 ^ 20) l (tracedPermPlay s.D cx.s.id o) s.traced :=
  s.verifiablePT (@completesIn .sponge ..) (brief ..) hl hv (fun _ => perm_refines o (@SuiteId.modes .sponge s _ e) _) (s.leak_verifiable hv).1

end Sylvanite.Headline
