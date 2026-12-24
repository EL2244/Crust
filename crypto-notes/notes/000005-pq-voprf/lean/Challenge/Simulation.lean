import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Code.Uc
import Sylvanite.Spec.Uc.JkxClaims
/-!
Simulation-based security of the OPRF, for code/core/src/api.rs. The functionality is ours (Spec/Uc/Functionality.lean); that
of JKX18 is in Spec/Uc/Jkx.lean. The count T is `ucWork` (Spec/Uc/Claims.lean), and the variable `m` is j, the number of
altered responses. Terms and conditions are those of Rom.lean.

Further conditions and limits.
- Environments are classical, the hash function is a random oracle and there are no traces. Clients are corrupted statically.
  Other protocols share the oracle on strings that the simulator leaves alone (`Untouched`).
- The PRF is queried at 2j + 1 points for each hash call. The factor in j is attained in P192T, where an adversary that
  alters j responses on one input and sees the outputs has j more targets for each guess (argued in the paper).
- R counts the rejected responses of all clients under all keys, and after R of them all clients stop.
- The filter on responses (Spec/Uc/Sealed.lean) models an authentic channel and goes on filtering after a server is
  corrupted. B192 realises the plain functionality at j = 0 only.
- The oracle calls of the simulators for both functionalities and of the reduction are bounded, their steps are not. The
  simulators decode by the axiom of choice, and not by an algorithm, the strings of one reserved kind and the strings of more
  than 2^64 words that stand for ill-formed proofs under the hash of the key id.
- Our functionality lets a simulator refuse any call except the honest response to an open session. A refused test of an
  output reports the output as wrong.
- That servers release only their own public keys is a check beside the functionality (`pinned`).
- Under the functionality of JKX18 each session starts when the adversary delivers a public key, which the client validates
  without a reference; the server argument of Eval is not read. Clients have no limit on rejected responses, j counts all
  responses delivered, and the session identifier is not hashed, so nothing is said about several instances.
-/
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
  sorry

end Sylvanite.Claim
