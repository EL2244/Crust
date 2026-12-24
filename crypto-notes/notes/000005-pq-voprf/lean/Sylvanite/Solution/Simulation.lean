import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Code.Uc
import Sylvanite.Spec.Uc.JkxClaims
import Sylvanite.Proof.Math.Uc.JkxCode
import Sylvanite.Proof.Impl.Uc
import Sylvanite.Proof.Headline
import Sylvanite.Proof.Math.Uc.FrugalSuites
namespace Sylvanite.Claim
open Final Impl ENNReal
set_option maxRecDepth 8000

/-- api.rs realises our OPRF functionality within ε_srv + 2 ε_cl(Q) + Q/2^126 for Q sessions, where T counts each hash call
2^9 (j + 1) times. The plain form holds if all but j responses are authenticated (B192: j = 0) and, with one input per
request, for any responses, where j counts all calls of Finalize. In the verifiable suites, if clients stop after R rejected
responses, the verifiable form holds for any responses, with j = 0 in T and R p_max added. For one key, one admissible tag
and input length and one input per request, the code also realises the functionality of JKX18 (Fig. 3) at the bound for any
responses plus a bound on failures of the honest server. The public key is the first message of each session, and that
functionality is taken with one amendment from their Appendix A: the adversary may send SndrComplete after a compromise.
Where the leakage of offline evaluations is shown, the adversary is also told of these evaluations.
About: source. Model: ROM. -/
theorem uc (s : SuiteId) : let S := s.row; let id := S.rust.id
    -- the calls of both simulators; servers release their own keys only
    Code.Frugal S.D id ∧
    (∀ free Leak (E : Uc.Env Rom free Leak Bool), (∀ m, Uc.sealed m (Uc.pinned E) = Uc.pinned (Uc.sealed m E)) ∧
      (∀ n, Within E Uc.Call.srvCalls Uc.Call.cliCalls n → Within (Uc.pinned E) Uc.Call.srvCalls Uc.Call.cliCalls n) ∧
      ∀ w n, Model.Calls E w n → Model.Calls (Uc.pinned E) w n) ∧
    -- authenticated responses, any responses, the verifiable functionality
    Code.SimulatesSealed S.D id S.plain ∧ (S.P.nMain = 1 → Code.Simulates S.D id S.plain) ∧
    (S.verifiable → Code.SimulatesVerifiable S.D id S.plain) ∧
    -- Fig. 3 of JKX18 as amended, for one key, tag and input length
    (S.P.nMain = 1 → ∀ twice h free, (∀ b, free b → Uc.Untouched S.C b) →
      Uc.Jkx.Fig3 (Z := S.C.suite _) (free := free) (Code.ucReal S.D id twice h) S.spec (S.D.ucSim.mapLeak Code.noAttempt) S.setup
        (S.D.ucRed Code.noAttempt) S.plain S.Allowed fun t => s.runFails 0 (2 ^ 42) + t ^ 2 / 2 ^ num(digestBits - 3)) :=
  have r : ∀ O (h : Hashing O), @Code.ApiRefines O h s.rust.id s.D.spec := fun O h => @SuiteId.code O h s _
  ⟨Code.frugal r (s.ucFrugal _), fun _ _ E => ⟨(Uc.sealed_pinned · E), fun _ => Uc.within_pinned, fun _ _ => Uc.calls_pinned⟩,
    Code.simulatesSealed r (s.simulatesSealed _), fun h => Code.simulates r (s.simulates h _),
    fun h => Code.simulatesVerifiable r (s.simulatesVerifiable h _), fun h₁ twice h free hf => by
      have R : Uc.Jkx.Runs (free := free) (fun lim E => Uc.real (Uc.lazyScheme s.setting) lim E true) (Uc.lazyScheme s.setting)
          s.row.Allowed fun t => s.runFails 0 (2 ^ 42) + t ^ 2 / 2 ^ num(digestBits - 3) :=
        s.std.runs s.supplies.prime fun _ => s.correctness (fun _ _ => .pure ..) (zero_add _).le
      refine Uc.Jkx.fig3 (Code.simulates r (s.simulates h₁ _) twice h free hf) (R.mapLeak Code.noAttempt fun lim E => ?_)
        (Eq.trans (b := s.setting.S₀.reqId) rfl rfl) h₁ (s.std.inert.mapLeak _)
      exact (congrFun (congrFun (congrFun (Code.ucReal_eq r twice h) free) lim) E).trans
        ((Uc.Supplies.real_eq (setup := (s.setup ·)) s.std _ lim E).trans (congrArg (· true) (Uc.real_mapLeak ..).symm))⟩

end Sylvanite.Claim
