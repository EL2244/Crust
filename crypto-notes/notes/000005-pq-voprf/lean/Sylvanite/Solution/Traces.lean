import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Quantum
import Sylvanite.Spec.Forms.LeakSim
import Sylvanite.Spec.Final.UnlinkTight
import Sylvanite.Spec.Final.QUnlinkTight
import Sylvanite.Spec.Traced.Final.Claims
import Sylvanite.Spec.Traced.Final.QRedClaims
import Sylvanite.Proof.HeadlineTrace
import Sylvanite.Proof.HeadlineLeakSim
import Sylvanite.Proof.HeadlineUnlink
import Sylvanite.Proof.HeadlineQTraced
import Sylvanite.Proof.HeadlineUnlinkQ
/-!
The games when every call that returns also reveals its trace: branches, indices, allocations and declassified values.

Conditions and limits.
- The traces of the hash layer depend on lengths only (`Leak.Dict`).
- One variant of the interface (`Mode`) and one hash layer serve all parties of a game. Clients that differ in these have
  different traces and are outside the claim.
- The games give no trace for deriving or shortening a key or for handing it out on corruption, and they call neither erasure
  nor the checksum of sum.rs.
- Each check of a request counts as 2^20 further hash calls and each check of a key as 2^23. In the QROM these are queries
  and enter the bounds squared.
- The reductions run an adversary that computes the traces, and the time for this is not counted.
-/
namespace Sylvanite.Claim
open Final Model Scheme Quantum Seeding Bridge QPrf Cost Impl Impl.Code ENNReal
set_option maxRecDepth 8000

open Headline

/-- For every hash function, api.rs with its traces refines the specification with its leakage completed, by a program that
may hash, from public and declassified values. At larger counts of hash calls, the bounds of `omu`, `prf`, `priv` and `ver`
hold with traces at Λ + 1 and 2 ε_ses, and those of `qomu`, `qprf` and `qpriv` at 2^5 ε_ses.
About: source. Model: ROM, QROM. -/
theorem traced (s : SuiteId) : ∃ tags : QPrf.TS.Tags s.q.T, ∀ [Leak.Dict] cx, s.row.Loads cx →
    let S := s.row; let c := 2 ^ 20
    TracedRefines S.D cx S.lo S.hi c ∧ SecureT S.D cx S.lo S.hi c S.traced ∧
    -- the hash calls of the simulator for POPRF, before the traces are completed
    Headline.CheapL S.D ∧
    (S.verifiable → VerifiableT S.D cx S.lo S.hi c S.traced ∧
      ∀ m, UnlinkRom (tracedPlay S.D cx m) S.P.nMain c S.traced) ∧
    -- quantum random oracle
    ∀ M, let k := S.qtraced; let Q := s.q
    (∀ pk, let U := Q.thin pk
      -- forgery without direct evaluation or sessions; privacy, simulated clients, keys
      (∀ κ₁ κ₂, QSecureT S.D cx S.lo S.hi c k 12 Q.g M (U.reds (K₁ := ℕ) (K₂ := ℕ) κ₁ κ₂ S.D.forgerL)) ∧
      -- forgery with all calls; passwords, by a search under one key
      (∀ π κ₁ κ₂, QSeekT S.D cx S.lo S.hi c k M (Count.heardAt c) U κ₁ κ₂ (Q.seekOmuT pk π) (Q.seekPwT pk π)) ∧
      -- pseudorandomness; passwords
      ∀ p π κ₁ κ₂ κ₃, QStopT S.D cx S.lo S.hi c k M (Count.heardAt c) U Q.T π κ₁ κ₂ Q.makerL
        (QPrfL.prfOn S.shows Q.T) (QPrfL.guessOn S.shows Q.T) (QPrfL.simulatorT (K := ℕ) S.shows Q.T U π tags p κ₃)) ∧
    -- verifiability and unlinking
    (S.verifiable → QVerifiableT S.D cx S.lo S.hi c k 12 M ∧
      ∀ m, UnlinkQrom (qtracedPlay S.D cx M m) S.P.nMain c 12 k) :=
  ⟨s.tags, fun [_] _ e => ⟨(s.apiTraced e).1, (s.apiTraced e).2, s.leak_simulator,
    fun v => ⟨s.traced_verifiable v e, s.unlink_traced v e⟩,
    fun M => ⟨fun pk => ⟨s.q_final e pk M, fun π => s.q_final_seek e pk π M, fun p π => s.q_final_stop e pk p π M⟩,
      fun v => ⟨s.q_final_verifiable v e M, (s.q_unlink_traced v e · M)⟩⟩⟩⟩

end Sylvanite.Claim
