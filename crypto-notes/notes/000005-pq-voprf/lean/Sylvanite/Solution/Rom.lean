import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Final.Loads
import Sylvanite.Spec.Final.UnlinkTight
import Sylvanite.Spec.Forms.Sim
import Sylvanite.Spec.Traced.Final.CrowdDefs
import Sylvanite.Proof.Headline
import Sylvanite.Proof.HeadlineLoads
import Sylvanite.Proof.HeadlineSim
import Sylvanite.Proof.HeadlineCrowd
import Sylvanite.Proof.HeadlineUnlink
/-!
The claims for code/core/src/api.rs in the random-oracle model. `n` counts the calls of the adversary `A`, and `T` bounds its
hash calls and those of the honest parties, plus what each statement adds. ε_srv is `S.server` and ε_cl(Q) is `S.client Q`. Λ
is `K`, ε_ses is 2^-b and p_max is 2^-e, for the fields of `Row` (Spec/Final/Claims.lean, Spec/Claims/Suite.lean). The
variables `g` and `p` are q_G and p_G, and in UNLINK `m` is n_t.

Conditions and limits.
- Reductions. In ε_srv, Module-LWE and the PRF appear as the advantages of explicit reductions, whose oracle calls are
  bounded (`Uses`). With all calls the PRF is queried at about T points. Steps are not bounded; `time` has bounds of the same
  form for other programs. The steps of simulators are not bounded either, and the outputs of simulated clients are not
  computed efficiently.
- Keys. A key comes from a seed or a master secret of `digestBytes` uniform bytes, used in one suite. Master secrets are not
  corrupted, and each label is used once.
- Outputs served. An answered request serves its outputs under its key and tag unless, under that key and tag, its ciphertext
  repeats that of an earlier answered request or of an honest client's. The inputs of a forgery are distinct, and none was
  evaluated directly or had its output revealed by a session. A watched session reveals its outputs on request; a relayed
  one reveals its verdict only.
- Passwords. There is one victim, all passwords have one length, and any q_G + 1 of them have mass at most p_G. Guesses are
  the inputs of answered requests, direct evaluations, tests and honest sessions with revealed outputs under the key and tag
  of a stolen output. Nothing is claimed once such a key is corrupted. The victim's sessions reveal verdicts only.
- Clients. They use validated keys, or short keys under a reference that was validated before; the game keeps this rule,
  api.rs does not. The two sides of a challenge share reference and tag, and the lengths of inputs are public.
- Revealed outputs. A simulated client may name a deviation of the server for each output, so revealed outputs are hidden
  only by `ver`. In exact simulation the deviations are ignored, and outputs are values of the function of the key. An output
  is hidden only among sessions that have accepted; a server shrinks this set by leaving sessions unanswered, which adds
  nothing to R.
- Rejected responses. The game keeps the count R for all clients together; api.rs keeps none. Where each client keeps its
  own count, a client that has stopped is recognisable.
- Target clients. In these forms the adversary also drives other honest clients, which have no limit and reveal their
  outputs, and the bounds count the target clients only. The forms exist in the games with traces only, at the constants and
  counts of `traced`. Target clients are fixed at load, share one count of rejected responses and take every side of a
  challenge. A load, start or finish of another client counts as 2^31, 2^38 or 2^5 hash calls.
-/
namespace Sylvanite.Claim
open Final Model Scheme Impl ENNReal
set_option maxRecDepth 8000

open Headline

/-- An adversary that sends requests, tests outputs and corrupts keys, with no direct evaluations and no honest sessions,
produces one valid output more than it was served under an uncorrupted key and one tag with probability at most ε_srv. The
reduction queries the PRF at a number of points linear in the requests and tests.
About: source. Model: ROM. -/
theorem omu (s : SuiteId) (twice h) : let S := s.row
    ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 → n.work ≤ T →
      (S.game twice h).servers (S.spec.omu A) ≤ S.server (S.forger.omu n.key A) n.key T ∧
      S.Uses (S.forger.omu n.key A) T n.eval n.check :=
  (s.apiSecure.2 twice h).omu

/-- Let the adversary also evaluate directly and watch or relay Q honest sessions. The probability of a one-more forgery and
the distance from a simulator with a random function (POPRF) are each at most ε_srv + ε_cl(Q). Among passwords of one length,
a password is guessed with probability at most p_G + ε_srv + ε_cl(Q) + ε_cl(Q'), where Q includes the victim's sessions with
honest servers and Q' counts those that the adversary answers itself.
About: source. Model: ROM. -/
theorem prf (s : SuiteId) (twice h) : let S := s.row; let Γ := S.game twice h
    -- forgery with all calls
    (∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
      Γ.servers (S.spec.omu A) ≤ S.server (S.forger.prf n.key (S.spec.omu A)) n.key T + S.client n.session T ∧
      S.Uses (S.forger.prf n.key (S.spec.omu A)) T n.eval n.hash) ∧
    -- POPRF, and the typed hash calls of its simulator
    (∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
      gap (Γ.servers A) (S.spec.ideal S.prfSim A true) ≤
        S.server (S.forger.prf n.key A) n.key T + S.client n.session T ∧
      S.Uses (S.forger.prf n.key A) T n.eval n.hash) ∧
    Headline.Cheap S.D ∧
    -- passwords of one length: any `g + 1` have mass at most `p`, for `g` guesses
    ∀ g p A n T, Within A Pw.srvCalls Pw.cliCalls n → 0 < n.key → n.work + 6 * n.hash ≤ T →
      Γ.pw g p A ≤ p + S.server (S.forger.pw n.key g p A) n.key T + S.client n.session T + S.client n.start T ∧
      S.Uses (S.forger.pw n.key g p A) T n.eval n.hash :=
  have c := s.apiSecure.2 twice h
  ⟨c.omuAll, c.poprf, s.simulator, c.password⟩

/-- With no hardness assumption, clients that run Q sessions against any server are within ε_cl(Q) of simulated clients. A
server that sees requests and verdicts distinguishes inputs of equal length with advantage at most 2 ε_cl(Q), and the same
bound holds for POPRIV1 with Q honest sessions. Except with probability ε_cl(0), a validated key has a key witness and is
bound to its reference. In the specification, for every hash function, the function of a generated key is that of Evaluate,
Verify compares with it, and the loads of a public key under one reference, full or short, give one client key. With traces,
Q may count the sessions of target clients only (POPRIV1 apart), as in `ver`.
About: model, source. Model: ROM. -/
theorem priv (s : SuiteId) (twice h) : let S := s.row; let Γ := S.game twice h
    -- laws of the specification for every hash function, which tie the function of a key and the simulated clients to the scheme
    (∀ H, S.spec.Consistent H ∧ S.spec.Verifies H ∧ S.sim.Names H ∧ S.sim.NamesShort H ∧ S.spec.LoadsAlike H) ∧
    -- simulated clients, who stop after `lim` rejected responses
    (∀ lim A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients lim A) ((S.spec.simulated S.sim false).withClients lim A true) ≤ S.client n.start T) ∧
    -- left or right inputs; Finalize reveals its verdict only
    (∀ A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
        (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * S.client n.start T) ∧
    -- POPRIV1
    (∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work ≤ T →
      gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
        (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * S.client n.session T) ∧
    -- keys
    (∀ A n T, AtClients A n → n.work ≤ T → Γ.key A ≤ S.client 0 T) ∧
    -- target clients among others, with traces at the constants of `traced`
    ∀ [Leak.Dict] cx, S.Loads cx → Code.CrowdT S.D cx S.lo S.hi (2 ^ 20) S.traced False :=
  have c := s.apiSecure.2 twice h
  ⟨fun H => have l := c.laws H; ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1, s.loadsAlike _ H⟩, c.sim, c.priv, c.popriv1, c.key,
    fun [_] _ e m => ⟨(s.crowd e m).1, False.elim⟩⟩

/-- In the verifiable suites, let all clients stop after R rejected responses. A wrong output, two outputs for one input and
the distance from exact simulation are each bounded by R p_max + ε_cl(Q), and the advantages in POPRIV2 and in the game of
batches, which reveal outputs once the sessions in question have accepted, by R p_max + 2 ε_cl(Q). If the game draws the
inputs from one distribution on strings of one length, one of n_t accepted outputs under one reference and tag is linked to
its place among them with probability at most 1/n_t + R p_max + ε_cl(Q), and at most (1 + c R p_max)/n_t + ε_cl(Q) for
c = 257/256 times the number of outputs of a request. With traces, at the constants of `traced`, R and Q may count the
rejected responses and sessions of target clients only, with the calls of other clients counted as hash calls.
About: source. Model: ROM. -/
theorem ver (s : SuiteId) (v : s.row.verifiable) (twice h) (R : ℕ) : let S := s.row; let Γ := S.game twice h
    -- verifiability and uniqueness
    (∀ A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
      Γ.verif R A ≤ R / 2 ^ S.e + S.client n.start T) ∧
    (∀ A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
      Γ.uniq R A ≤ R / 2 ^ S.e + S.client n.start T) ∧
    -- exact simulation
    (∀ A n T, AtClients A n → n.work + R ≤ T →
      gap (Γ.clients R A) ((S.spec.simulated S.sim true).withClients R A true) ≤
        R / 2 ^ S.e + S.client n.start T) ∧
    -- POPRIV2
    (∀ A n T, Within A (fun _ => []) Pop2.calls n → n.work + R ≤ T →
      gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
        (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
        R / 2 ^ S.e + 2 * S.client n.start T) ∧
    -- batches
    (∀ (m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n → n.work + R ≤ T →
      gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
        (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ R / 2 ^ S.e + 2 * S.client n.start T) ∧
    -- UNLINK, for inputs drawn from `D` with one length for each head
    (∀ (m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n T, (∀ x, ∀ y ∈ (D x).support, y.length = len x) →
      Within A (fun _ => []) Unlink.calls n →
      let wins := Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.P.nMain m) A {})
      (n.work + R ≤ T → wins ≤ (m : ℝ≥0∞)⁻¹ + (R / 2 ^ S.e + S.client n.start T)) ∧
      (n.work ≤ T → wins ≤ (1 + S.P.nMain * (R * (257 / 256 / 2 ^ S.e))) / m + S.client n.start T)) ∧
    -- target clients among others, with traces at the constants of `traced`
    ∀ [Leak.Dict] cx, S.Loads cx →
      Code.CrowdT S.D cx S.lo S.hi (2 ^ 20) S.traced S.verifiable ∧ Code.CrowdUnlinkT S.D cx S.lo S.hi (2 ^ 20) S.traced :=
  have d := s.apiVerifiable v twice h
  ⟨d.verif R, d.uniq R, d.exact R, d.popriv2 R, d.batch R, fun m D len A n T a b => ⟨d.unlink R m D len A n T a b, fun t =>
    ((s.unlink v).2 twice h R m D len A n 0 T a b (by simpa [Count.told, Count.work] using t)).trans_eq (add_zero _)⟩,
    fun [_] _ e => ⟨s.crowd e, s.crowd_unlink v e⟩⟩

end Sylvanite.Claim
