import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Quantum
import Sylvanite.Spec.Final.Loads
import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Spec.Final.QUnlinkTight
import Sylvanite.Spec.Traced.Final.CrowdDefs
import Sylvanite.Proof.HeadlineCrowd
import Sylvanite.Proof.HeadlineLoads
import Sylvanite.Proof.HeadlineQLists
import Sylvanite.Proof.HeadlineQRed
import Sylvanite.Proof.HeadlineUnlinkQ
/-!
The claims in the quantum random-oracle model: the adversary holds the register `M` and queries the hash function in
superposition. The reductions and the simulator for POPRF are programs on lists: they keep the oracle as sorted lists, so
that their operations can be counted. `pk`, `pick` and `π` are choices that these programs make, and `κ₁`, `κ₂`, `κ₃` order
their lists. `tags` is a proof that a tag hash has at most 65 strings, so `qprf` and `live` name the same simulator. In `qprf`
the paper's a is `dist`, its a' is `d`, and the numbers of queries and requests among which a reduction picks the one at
which it stops the adversary are `a` and `e`.

Conditions and limits.
- Queries are sequential, calls to honest parties are classical, and no advice depends on the oracle.
- `Uses`, `Frugal` and `FrugalM` count the queries and operations of an experiment, not its time or classical work. `time`
  carries the counts of PRF queries, tables and operations over to the programs whose advantages appear in the bounds.
  The counts of superposition queries and measurements, and the clauses on prices, are about the experiment only.
- The factor on p_G in the second bound on passwords grows with Λ and the number of keys.
- Every distribution of passwords that the adversary can name has one length and gives any q_G + 1 passwords mass at most
  p_G.
- ε_cl(Q) becomes `Numbers.qsessions` (for POPRIV1 `qmade`), and R p_max becomes `qtries`, which is 513/512 times it.
- The simulator for POPRF depends on the number of keys and on the bound on queries.
- The conditions of Rom.lean on keys, passwords, clients, outputs, rejected responses and target clients hold here too. The
  calls of other clients count as superposition queries, 2^38 for each session that they start, and so enter the bounds
  squared.
- No bound reaches NIST's category 3. SOUNDNESS.md ("Where the bounds end") gives the counts at which the bounds become
  vacuous.
-/
namespace Sylvanite.Claim
open Final Model Scheme Quantum Seeding Bridge QPrf Cost Impl Impl.Code ENNReal
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]
set_option maxRecDepth 8000

/-- The probability of a one-more forgery is bounded by the advantages of explicit reductions against Module-LWE and the PRF,
multiplied by Λ and the number of keys and linear up to cross terms, and by statistical terms, of which the one that limits
the number of queries is quadratic in it. One bound holds without direct evaluations and honest sessions, and a weaker one
with all calls. The reductions query the PRF classically, and their queries and operations are counted.
About: source. Model: QROM. -/
theorem qomu (s : SuiteId) (twice h) (M : Reg Bytes) (pk π κ₁) (κ₂ : M.D ↪ K₂) :
    let S := s.row; let k := S.plain; let Γ := S.qgame twice h M; let U := s.q.thin pk
    -- no direct evaluation, no honest session
    (∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
      n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 11 * n.eval + 2 ^ 3 * n.check + 2 ^ 10 ≤ T →
      let B := S.D.forger noAttempt n.key A
      Γ.servers (S.qspec.omu A) ≤
        k.qserver s.q.g (hardSum S.P (U.play (K₁ := K₁) κ₁ κ₂ T B)) n.key n.eval n.sharp T ∧
      U.Uses B (2 ^ 42) T (2 ^ 32 * T) n.eval ((2 * S.P.nMain + S.P.nChk) * n.eval + n.check + 1) ∧ U.Plain B A) ∧
    -- all calls
    ∀ A n u T, AtServers A n → n.key = u + 1 → n.work + 2 ^ 11 * n.session ≤ T →
      let B := U.seekOmu s.q.T π noAttempt u A
      Γ.servers (S.qspec.omu A) ≤
        k.qfind (U.assumed κ₁ κ₂ n.hash B) ((n.check + 1) / 2 ^ num(digestBits)) n.key n.few n.heard T +
        n.key * (k.qseen n T + derived n.key T) + derived n.key T ∧
      U.Frugal B A T n.ops n.eval (n.symbols S.Z + (n.eval * S.P.nMain + 1)) :=
  ⟨s.q_code_red pk M κ₁ κ₂ twice h, (s.q_code_search_red pk π M κ₁ κ₂ twice h).1⟩

/-- Let a be the sum of statistical terms and the square roots of the advantages of two explicit reductions against
Module-LWE and the PRF, multiplied by counts of queries and requests and by the square roots of Λ and of the number of keys.
Up to further statistical terms, the servers are within 2a of a simulator with a random function (POPRF), and among passwords
of one length a password is guessed with probability at most (√p_G + a)². If all stolen outputs are under one key fixed in
advance, a second bound on guessing rests on one reduction and multiplies p_G by a factor.
About: source. Model: QROM. -/
theorem qprf (s : SuiteId) : ∃ tags : QPrf.TS.Tags s.q.T, ∀ (twice h) (M : Reg Bytes) (pk π),
    let S := s.row; let k := S.plain; let Γ := S.qgame twice h M; let U := s.q.thin pk; let G := s.q.T
    (∀ pick κ₁ κ₂ κ₃, let Y := U.simulator (K := K₃) G π noAttempt tags pick κ₃
      let dist := U.dist (M := M) (α := Bool) (K₁ := K₁) (K₂ := K₂) G π κ₁ κ₂ (.plain G) k
      -- pseudorandomness
      ((∀ u V, (Y u V).Cheap (u + 1)) ∧
      ∀ A n q u (e a : ℕ+) V, AtServers A n → Aims A q → n.key = u + 1 → n.eval ≤ e → n.aim q ≤ a →
        n.work + 2 ^ 11 * n.session ≤ V →
        let B := G.restS (upA G.β.lower askStr (seeing (Srv.relabel noAttempt) A))
        let d := dist u B e a n.few n.heard V + rt n.key / 2 ^ 115
        Γ.servers A ≤ (rt (S.qspec.ideal (Y u a).simulator A true) + d) ^ 2 + k.qseen n V ∧
        gap (Γ.servers A) (S.qspec.ideal (Y u a).simulator A true) ≤ 2 * d + k.qseen n V ∧
        U.FrugalM G π (.plain G) u B A V n.ops n.eval) ∧
      -- passwords
      ∀ g p A n q u (e a : ℕ+) V, Within A Pw.srvCalls Pw.cliCalls n → Aims A q → n.key = u + 1 →
        n.eval ≤ e → n.aim q ≤ a → Calls A (Pw.wLoose g p) 0 → n.work + 2 ^ 11 * n.session ≤ V →
        let B := G.restS (pwPlain G.sim g (upA G.β.lower askStr (seeing (Pw.relabel noAttempt) A)))
        Γ.pw g p A ≤ (rt p + dist u B e a n.few n.heard V) ^ 2 + k.qseen n V + k.qvictim n V ∧
        U.FrugalM G π (.plain G) u B A V n.ops n.eval) ∧
    -- passwords, by a search under one key
    ∀ κ₁ (κ₂ : M.D ↪ K₂), U.GuessingOne (K₁ := K₁) κ₁ κ₂ Γ k (U.seekPw G π noAttempt) :=
  ⟨s.tags, fun twice h M pk π => ⟨fun p κ₁ κ₂ κ₃ => s.q_code_prf_red pk p π M κ₁ κ₂ κ₃ twice h,
    fun κ₁ κ₂ => (s.q_code_search_red pk π M κ₁ κ₂ twice h).2⟩⟩

/-- With no hardness assumption, the laws and bounds of `priv` and, in the verifiable suites, those of `ver` hold with the
quantum forms of ε_cl and with about the same p_max. Outside POPRIV1 the term that limits the number of hash queries is
quadratic in it. The laws are those of the specification. The forms for target clients hold with traces, at the counts and
constants that `traced` has in the QROM.
About: model, source. Model: QROM. -/
theorem qpriv (s : SuiteId) (twice h) (M : Reg Bytes) :
    let S := s.row; let k := S.plain; let Γ := S.qgame twice h M; let X := S.qclients
    -- laws of the specification for every hash function, which tie the function of a key and the simulated clients to the scheme
    (∀ H, S.qspec.Consistent H ∧ S.qspec.Verifies H ∧ X.Names H ∧ X.NamesShort H ∧ S.qspec.LoadsAlike H) ∧
    -- POPRIV1
    (∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work + 2 ^ 11 * n.session ≤ T →
      gap (Γ.servers (Prod.fst <$> wrap (trans false) A ())) (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤
        2 * k.qmade n.session (n.light 12) T) ∧
    -- left or right input
    (∀ A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
        (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.qsessions n.start (n.light 12) T) ∧
    -- simulated clients
    (∀ lim A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients lim A) ((S.qspec.simulated X false).withClients lim A true) ≤ k.qsessions n.start (n.light 12) T) ∧
    -- keys
    (∀ A n T, AtClients A n → n.work ≤ T → Γ.key A ≤ k.qsessions 0 (n.light 12) T) ∧
    -- verifiability, uniqueness, exact simulation, POPRIV2, batches, unlinking
    (S.verifiable → QVerifiable Γ S.qspec X k 12 ∧ UnlinkQrom Γ S.P.nMain 0 12 k) ∧
    -- target clients among others, with traces at the constants `qtraced`
    ∀ [Leak.Dict] cx, S.Loads cx → QCrowdT S.D cx S.lo S.hi (2 ^ 20) S.qtraced (S.verifiable = true) 12 M ∧
      (S.verifiable → CrowdUnlinkQ S.D cx S.lo S.hi (2 ^ 20) S.qtraced 12 M) :=
  have a := Code.qholds (D := s.D) (claim := fun Γ => s.D.QPrivate Γ _ 12 noAttempt)
    (fun O h => @SuiteId.code O h s _) (s.qprivate _ M) twice h
  ⟨fun H => have l := a.laws H; ⟨l.1, l.2.1, l.2.2.1, l.2.2.2, s.loadsAlike _ H⟩, a.popriv1, a.priv, a.sim, a.key,
    fun hv => ⟨Code.qholds (D := s.D) (claim := fun Γ => s.D.QVerifiable Γ _ 12 noAttempt)
      (fun O h => @SuiteId.code O h s _) (s.qverifiable hv _ M) twice h, (s.q_unlink hv M).2 twice h⟩,
    fun [_] _ e => ⟨s.q_crowd e M, fun hv => s.q_crowd_unlink hv e M⟩⟩

end Sylvanite.Claim
