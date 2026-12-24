import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Sponge.Defined
import Sylvanite.Spec.Sponge.Live
import Sylvanite.Spec.Sponge.TracedClaims
import Sylvanite.Spec.Code.Final.Perm
import Sylvanite.Spec.Final.UnlinkTight
import Sylvanite.Spec.Traced.Final.Perm
import Sylvanite.Spec.Traced.Final.DefinedDefs
import Sylvanite.Proof.HeadlineKeccak
import Sylvanite.Proof.HeadlineKeccakTrace
import Sylvanite.Proof.HeadlineDefinedTrace
import Sylvanite.Proof.HeadlineUnlink
/-!
The claims when only Keccak-f[1600] is ideal. `slack N` is N^2 / 2^512, where N counts the calls of the permutation, the
blocks hashed and 2^57 for each call of an honest party, in some games more (Spec/Sponge/Claims.lean).

Conditions and limits.
- The adversary is classical and calls the permutation in both directions. Its hash inputs have at most `l` blocks and its
  labels at most `l` − 1. The bounds on games are for `l` at least 2^15, with traces 2^17; reductions and ideal worlds run the
  simulator of the sponge for this `l`.
- The conditions of Rom.lean on reductions, keys, outputs, passwords, clients and rejected responses hold here too.
- Without traces, the finer bound on unlinking and the failures in the ideal world are left out.
- The calls of the POPRF simulator are not counted here.
- The equality with the code at Keccak-f leaves out the honest runs and the runs of Blind of `live`.
- There is no form for target clients: R and the sessions are counted over all clients.
-/
namespace Sylvanite.Claim
open Final Impl Code ENNReal
set_option maxRecDepth 8000

open Headline

/-- The sponge with one block of output gives the first 136 bytes of SHAKE256 over Keccak-f, and over a random permutation it
is indifferentiable from a random oracle at a loss of N^2 / 2^512, where N counts calls of the permutation and hashed blocks.
For api.rs with sponge.rs over a random permutation, the classical bounds of `live`, `omu`, `prf`, `priv`, `ver` and `traced`
hold with this term added, twice between two real worlds, where N also counts 2^57 for each call of an honest party. At
Keccak-f these games are those of the code with SHAKE256.
About: source. Model: Keccak-f. -/
theorem perm (s : SuiteId) (l : ℕ) : let S := s.row
    -- the sponge is SHAKE256 at Keccak-f, and indifferentiable from a random oracle
    (Shake.sponge.hash Shake.keccakPerm = Hash.shakeBlock ∧ Shake.sponge.Indiff l slack) ∧
    -- without traces
    (∀ twice, 2 ^ 15 ≤ l → let Γ := permPlay S.D S.rust.id twice
      ShipsKeccak S.D S.rust.id twice ∧ S.D.SecureP l noAttempt Γ S.plain ∧
      (S.verifiable → S.D.VerifiableP l noAttempt Γ S.plain) ∧
      DefinedP l Γ S.spec S.plain S.Allowed S.blindBits S.tagBits ∧
      ∀ q T, q + 2 ^ 42 ≤ T →
        (∀ A, (∀ seed pk, Shake.sponge.Bounded l (A seed pk) q) →
          Shake.sponge.honestFails (fun π => S.api twice (.perm π)) S.Allowed A ≤ s.runFails q T + slack (q + 2 ^ 57)) ∧
        ∀ A, Shake.sponge.Bounded l A q →
          Shake.sponge.blindFails (fun π => S.api twice (.perm π)) S.Allowed A ≤ s.blindFails q T + slack (q + 2 ^ 57)) ∧
    -- with traces, those of the sponge included
    ∀ cx, S.Loads cx → 2 ^ 17 ≤ l →
      (∀ o, let E := completeP cx S.P S.lo S.hi (2 ^ 20) o; let Γ := tracedPermPlay S.D cx.s.id o
        RefinesTraced S.D o cx S.lo S.hi (2 ^ 20) ∧ ShipsTraced S.D cx.s.id o ∧
        S.D.SecurePT E (2 ^ 20) l Γ S.traced ∧
        (S.verifiable → S.D.VerifiablePT E (2 ^ 20) l Γ S.traced ∧
          UnlinkTight Γ (fun A n N => WithinP l A (fun _ => []) Unlink.calls n N) S.P.nMain (2 ^ 20) S.traced slack)) ∧
      DefinedPT S.D cx S.lo S.hi (2 ^ 20) S.traced S.blindBits S.tagBits l :=
  ⟨sponge l, fun t h => ⟨(s.perm_code t l h).1, (s.perm_code t l h).2, (s.perm_code_verifiable · t l h), s.perm_defined t l h,
      s.perm_live_code t l h⟩,
    fun _ e h => ⟨fun o => have p := s.perm_traced e o l h
      ⟨p.1.1, p.1.2, p.2, fun v => ⟨s.perm_traced_verifiable v e o l h, s.perm_unlink_traced v e o l h⟩⟩,
      s.perm_defined_traced e l h⟩⟩

end Sylvanite.Claim
