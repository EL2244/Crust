import Sylvanite.Spec.Suite
import Sylvanite.Proof.HeadlinePasswordsPorterStretched
import Sylvanite.Spec.Claims.Hardening
import Sylvanite.Proof.HeadlinePasswordsAccounts
import Sylvanite.Proof.HeadlinePasswordsIndWebProbe
import Sylvanite.Proof.Impl.Pw.WebProbeQuota
import Sylvanite.Proof.HeadlinePasswordsPorterRaid
import Sylvanite.Proof.HeadlinePasswordsPorterSealed
import Sylvanite.Proof.HeadlinePasswordsPorterOffline
import Sylvanite.Proof.HeadlinePasswordsPorterSealedOffline
import Sylvanite.Proof.HeadlinePasswordsPorterLive
import Sylvanite.Proof.HeadlinePasswordsPorterRules
import Sylvanite.Proof.HeadlinePasswordsPorterCapped
import Sylvanite.Proof.Impl.Pw.PorterCurrent
import Sylvanite.Proof.Impl.Pw.YardDrained
import Sylvanite.Proof.Math.Passwords.WebProbeDrawn
import Sylvanite.Proof.HeadlinePasswordsLimitedNoted
import Sylvanite.Proof.Impl.Pw.LimitRaidJoined
import Sylvanite.Proof.Impl.Pw.LimitMoreJoined
import Sylvanite.Proof.Impl.Pw.LimitBlindApi
import Sylvanite.Proof.Impl.Pw.Clip
namespace Sylvanite.Claim
open Final Final.Uc Suites Pw Impl Impl.Pw Impl.Code Quantum Headline ENNReal Aeneas.Std
set_option maxRecDepth 8000

theorem PwId.eq_row (s : PwId) : ∃ t : SuiteId, t.tagged ∧ s.row = t.row := by
  cases s
  exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]

theorem follows (s : SuiteId) : s.row.Follows := ⟨fun O h => @SuiteId.code O h s _, s.brief _, uniformDigest_eq⟩

/-- On porter.rs with the service of harden.rs, a classical attacker with stolen records and q_G guesses names the one hidden
password, without first forging a record, with probability at most p_G + ε_uc plus statistical terms, where ε_uc is the bound
of `uc` (ε_srv + 2 ε_cl and a small term). Like bounds hold for forging a record and, with ε_uc for each world, for telling a
data key from random, with p_G the mass of any q_G passwords. They also hold offline: once the key of a stolen record is
corrupted, each answer to any user counts as two guesses, and each hash query as one or, for naming and forging with Argon2id
a random function, each call of Argon2id at the costs in use. A wrong verdict on the service's answers has probability at
most ε_uc plus a statistical term. On an open channel, and for verdicts on any answer (V192T), ε_uc grows by 4 p_max for each
login, enrolment or second step of any user; honest failure counts that allow R rejected responses cap this at R p_max, for
verdicts and where hash queries are the offline guesses. For every hash function the code plays the games of the
specification without a crash (those with Argon2id random apart), the web server keeps its rules on records, and the quota
bounds the requests that the service answers under the tags of stolen records. With the library's hash layer and shapes of
keys, one honest run (enrolment, logins, a renewal, a change) fails with probability at most 2^-66.
About: source, in a model of the host. Model: ROM. -/
theorem harden (s : PwId) : let S := s.row
    ∃ f : S.Follows, (∃ g : Given, g.Shipped S.rust.id) ∧ ∀ g : Given, let X := S.pw f g; let T := S.D.lazySpec.mapLeak noAttempt
    let o := S.plainTerm g.hard; let v := S.verTerm g.hard
    let work := Raid.raidWork (2 ^ 31) (2 ^ 42); let slip := slipErr romErr (2 ^ 31) (2 ^ 42)
    -- guessing and forging, data keys; the same with offline search; guessing and forging with Argon2id a random function
    let P [Raid.Channel] o :=
      YardPlay.RaidedOnCode X .rom o work romTwin romErr slip (Yard.thief X.shapes T g.hard) ∧
      YardPlay.GuardedOnCode X .rom o work romTwin romErr slip (Headline.swap g.hard X.shapes T) ∧
      YardPlay.RaidedOffOnCode X .rom o work romTwin romErr ∧ YardPlay.SealedOffOnCode X .rom o work romTwin romErr ∧
      YardPlay.StretchedOnCode X .rom o (Raid.Argon.argWork (2 ^ 31) (2 ^ 42)) romTwin Raid.Argon.argErr slip
        (Yard.thiefA X.shapes T g.hard)
    (@P .closed o ∧ (S.verifiable → @P .opened v ∧
      -- on the open channel behind honest failure counts, p_max counts once for each rejected response that they allow
      ∀ r u t₀ t₁, Window (r, r) t₀ t₁ →
        @YardPlay.KeptOnCode .opened X _ .rom (v.cap (units 1 r u t₀ t₁)) work romTwin romErr r u t₀ t₁)) ∧
    (∀ [Raid.Channel],
      -- these games on the code never crash and are those of Spec/Passwords/Yard*
      (∀ rates (t : Final.Bytes) n p, t.length < 2 ^ 20 →
        let r := ratesV rates
        X.Same .rom (YardPlay.onGuessing X rates t n p) (Yard.guessing X.shapes r t n p) ∧
        X.Same .rom (YardPlay.onForging X rates t n p) (Yard.forging X.shapes r t n p) ∧
        (∀ who b, X.Same .rom (YardPlay.onSealed X rates t who n p b) (Yard.sealed X.shapes r t who n p b)) ∧
        ∀ off, X.Same .rom (YardPlay.onGuessingOff X rates t off n p) (Yard.guessingOff X.shapes r t off n p) ∧
          X.Same .rom (YardPlay.onForgingOff X rates t off n p) (Yard.forgingOff X.shapes r t off n p) ∧
          ∀ who b, X.Same .rom (YardPlay.onSealedOff X rates t who off n p b) (Yard.sealedOff X.shapes r t who off n p b)) ∧
      -- verdicts, with any failure counts and behind honest ones
      (∀ rate u t₀ t₁, Window (rateV rate, rateV rate) t₀ t₁ →
        let δ b := romErr b.calls (work b)
        YardPlay.SureOnCode X .rom false rate u t₀ t₁ o δ o ∧
        (S.verifiable → YardPlay.SureOnCode X .rom true rate u t₀ t₁ v δ (v.cap (units 1 (rateV rate) u t₀ t₁)))) ∧
      -- the rules and the quotas for one password and for each tag: the code plays these games of the specification and wins
      -- them for every hash function; in the ROM the first quota bounds guesses
      X.Same .rom (RulesPlay.onCurrent X) (Rules.current X.shapes Rules.shipped) ∧
      (∀ A, Never .rom (RulesPlay.onCurrent X) A) ∧ YardPlay.Thrifty X .rom ∧ YardPlay.Drained X .rom ∧
      (∀ l : Limit, LimitPlay.Rationed X .rom l.J l.rate l.zero l.n l.t₀ l.t₁) ∧
      -- the queries of the reductions in the games at which the terms are taken
      (∀ r n p, S.Spares g.hard (Raid.guessing X.shapes r false n p) Raid.Op.weights ∧
        S.Spares g.hard (Raid.forging X.shapes r false n p) Raid.Op.weights ∧
        (∀ b, S.Spares g.hard (Raid.sealed X.shapes r false n p b) Raid.Op.weights) ∧
        S.Spares g.hard (Raid.guessing X.shapes r true n p).stretched Raid.Op.weights.stretched ∧
        S.Spares g.hard (Raid.forging X.shapes r true n p).stretched Raid.Op.weights.stretched ∧ ∀ t,
        (∀ off, S.Spares g.hard (Yard.guessingOff X.shapes r t off n p) Yard.Op.weights ∧
          S.Spares g.hard (Yard.forgingOff X.shapes r t off n p) Yard.Op.weights ∧
          ∀ who b, S.Spares g.hard (Yard.sealedOff X.shapes r t who off n p b) Yard.Op.weights) ∧
        ∀ firm, S.Spares g.hard (Yard.eye X.shapes r t firm).heeded Yard.Op.weights) ∧
      -- cutting oversized calls and keeping the failure counts stay within the budget
      ∀ α (o : Oprf Rom (Option Bool)) b T,
        (∀ η G RG (c : CodeGame η G RG α) w A, o.Covers w b T A → o.Covers w b T (c.clip A)) ∧
        ∀ r u t₀ t₁ (A : Adv Rom (Option Bool) _ _ α),
          o.Covers (Yard.Op.weights.timed u t₀ t₁) b T A → o.Covers Yard.Op.weights b T ((Yard.keeper r u t₀ t₁).adv A)) ∧
    -- honest keys have a shape and an honest run succeeds
    (g.Shipped S.rust.id → (∀ sk, ∃ x, X.shapes (X.S.ref sk) = some x ∧ x.verifiable = S.verifiable) ∧ Carries X) := by
  obtain ⟨s, ht, e⟩ := s.eq_row
  rw [e]
  have q O := Model.Pointwise.fixed (Q := Final.Bytes) (R := H) O
  have dom : s.C.id < 256 := by cases s <;> decide
  have spares {G RG α} {γ : Pw.Game G RG α} {w} (hard) (C : ∀ U, Covered γ w U) : s.row.Spares hard γ w :=
    ⟨Sure.at_plain C _ hard dom (s.simulates (s.oneInput ht) _), fun hv => ⟨Sure.at_of C fun n g t E ok u w c _ =>
      (s.simulatesVerifiable hv _ _ (fun b e => .inl (outside_of_free _ dom b e).1) n.finish E n g.1 t w c u ok).2,
      fun R => Sure.at_capped C _ hard R dom (s.simulatesVerifiable hv _)⟩⟩
  refine ⟨follows s, ⟨.code _ false (fun _ _ _ => []) (by simp), .inl rfl⟩, fun g => ⟨?_, fun [_] => ⟨fun r t n p h =>
    ⟨YardPlay.yard_code _ _ r h _ (Yard.guessing_linear _ _ t n p), YardPlay.yard_code _ _ r h _ (Yard.forging_linear _ _ t n p),
      fun w b => YardPlay.kept_code _ _ r h w b _ (Yard.sealed_linear _ _ t w n p b), fun o =>
      ⟨YardPlay.yardOff_code _ _ r h _ (Yard.guessingOff_linear _ _ t o n p),
        YardPlay.yardOff_code _ _ r h _ (Yard.forgingOff_linear _ _ t o n p),
        fun w b => YardPlay.keptOff_code _ _ r h w b _ (Yard.sealedOff_linear _ _ t w o n p b)⟩⟩, fun _ u _ _ W => ?_,
    RulesPlay.current_same _ _ .rom q, RulesPlay.current_code _ _ q, YardPlay.thrifty _ _ q, YardPlay.drained _ _ q, fun l => LimitPlay.rationed _ _ _ _ _ _ l.spec l.empty q,
    fun r n p => ⟨spares _ fun _ => Raid.raid_covered .., spares _ fun _ => Raid.raid_covered ..,
      fun _ => spares _ fun _ => Raid.raid_covered .., spares _ fun _ => Raid.Argon.Covered.stretched (Raid.raid_covered ..),
      spares _ fun _ => Raid.Argon.Covered.stretched (Raid.raid_covered ..), fun t =>
      ⟨fun _ => ⟨spares _ fun _ => Yard.yardOff_covered .., spares _ fun _ => Yard.yardOff_covered ..,
        fun _ _ => spares _ fun _ => Yard.keptOff_covered ..⟩,
        fun firm => spares _ fun U => (Yard.failing_covered _ r t firm U).watch⟩⟩,
    fun _ o _ _ => ⟨fun _ _ _ c _ _ => c.clip_covers, fun _ _ _ _ => pw_porter_covers o _ _ _ _ _ _⟩⟩,
    fun h => ⟨pw_code_shapes g s ht h,
      fun _ _ _ _ _ _ _ _ _ _ _ a b c d e i j => YardStory.porter_carried_code g _ ⟨s, ht, h, rfl⟩ a b c d e i j⟩⟩⟩
  exacts [⟨⟨s.web_raid_code g ht, s.web_sealed_code g ht, s.web_offline_code g ht, s.web_sealed_offline_code g ht,
      s.web_stretched_code g ht⟩, fun hv =>
      ⟨⟨s.web_open_raid_code g ht hv, s.web_open_sealed_code g ht hv, s.web_open_offline_code g ht hv,
        s.web_open_sealed_offline_code g ht hv, s.web_open_stretched_code g ht hv⟩,
        fun _ u _ _ W => s.web_open_capped_code g ht hv u W⟩⟩,
    ⟨s.porter_sure_code g u W ht, s.porter_open_sure_code g u W ht⟩]

/-- No hardness assumption is used. What the service, the network and the web server's callers see of porter.rs is
statistically close to an explicit simulation from the inputs and a listed leakage of each account (`Account.leakage`), and
accounts with equal leakage can be exchanged from some step on at twice that distance. Until one passes, logins and changes
under a name not tried before do not reveal whether it has a record, to those who saw no message under its handle, once the
service's earlier charges to that handle have refilled, and unless the record's key is live but no longer current; the
handles that the web server draws are uniform. Up to statistical terms, a
malicious service without records or calls to the web server learns from the steps of harden.rs and limit.rs handles,
verdicts, stale records and repeats of an unknown name, but no password, name or data key passed to these steps (the data
keys compared have equal lengths), and it cannot make one record serve two tenants, names, passwords or data keys. In V192T
it gets the right password judged wrong with probability at most R p_max (QROM: times 513/512) plus statistical terms, for R
rejected responses allowed.
About: source, in a model of the host. Model: ROM, QROM. -/
theorem hidden (s : PwId) : let S := s.row
    ∃ f : S.Follows, ∀ g : Given, let X := S.pw f g
    -- a malicious service, without records or calls to the web server
    (∀ l : Limit,
      l.Blinds X .rom (freePlain S.plain 0) (Harden.rogueWork (2 ^ 31) (2 ^ 42)) (romErr 0) ∧
      (S.verifiable → l.Undenied X .rom (freeVer S.plain 0)) ∧ ∀ M,
      l.Blinds X (slicesQ M) (qfreeOprf M S.plain false) (Harden.rogueWork 57 (2 ^ 47)) (qromErr 0) ∧
      (S.verifiable → l.Undenied X (slicesQ M) (qfreeOprf M S.plain true))) ∧
    (∀ n t r, Window (rateV r, rateV r) 0 t → ∃ l : Limit, l.n = n ∧ l.rate = r ∧ l.t₀ = 0 ∧ l.t₁ = t) ∧
    -- simulation and exchange of accounts
    AccountPlay.OnCode X .rom (freePlain S.plain 0) (Harden.rogueWork (2 ^ 31) (2 ^ 42)) (accountErr romErr) ∧
    (∀ M, AccountPlay.OnCode X (slicesQ M) (qfreeOprf M S.plain false) (Harden.rogueWork 57 (2 ^ 47)) (accountErr qromErr)) ∧
    -- whether a name has a record; the same behind the quota of an honest service
    ProbePlay.OnCode X .rom probeWork probeRom ∧ (∀ M, ProbePlay.OnCode X (slicesQ M) probeWork probeQrom) ∧
    ProbePlay.Refilled X .rom probeWork probeRom ∧ (∀ M, ProbePlay.Refilled X (slicesQ M) probeWork probeQrom) ∧
    -- what the leakage can hold; handles are drawn; the games on the code never crash and are those of the specification
    Account.Told ∧ Probe.Drawn ∧ ∀ (M : Model Final.Bytes H) (N : M.Slices),
      (∀ r, Account.Unsplit (M := M) (Leak := Option Bool) X.shapes r) ∧
      Account.Unmarked (M := M) (Leak := Option Bool) X.shapes ∧
      (∀ l : Limit, l.Plays X N) ∧ X.Same N (AccountPlay.onPorter X) (Account.clients X.shapes).game ∧
      ∀ b j, X.Same N (ProbePlay.onProbe X b j) (Probe.probing X.shapes b j) := by
  obtain ⟨s, ht, e⟩ := s.eq_row
  rw [e]
  refine ⟨follows s, fun g => ?_⟩
  have k M := pw_accounts_kinds (Leak := Option Bool) (s.row.pw (follows s) g).shapes M
  have a (l : Limit) := pw_rogue_free_limited noAttempt g.hard (s.row.pw (follows s) g).shapes l.n l.window s ht
  have b (l : Limit) M := pw_q_rogue_free_limited noAttempt g.hard (s.row.pw (follows s) g).shapes M l.n l.window s ht
  have blinds (l : Limit) X {M} (N : Model.Slices M) {o w δ}
      (h : Harden.Blinded (rateV l.rate) l.n l.t₀ l.t₁ X.played X.shapes o w δ) : l.Blinds X N o w δ :=
    ⟨LimitBlind.onCode _ _ l.spec l.empty h, fun A b c =>
      ((LimitPlay.binding_limited_code X N l.spec l.rate l.empty _ _ _ A).1 (Classical.arbitrary _) true).trans_le (h.binding _ b
        ⟨clip_cost _ c.hash, clip_cost _ c.keys, clip_cost _ c.thefts, clip_cost _ c.own, clip_cost _ c.calls, c.pos⟩)⟩
  refine ⟨fun l => ?_, fun n t r W => ⟨⟨_, _, mapLedger_spec, fun _ => 0#u64, rfl, r, n, 0, t, W⟩, rfl, rfl, rfl, rfl⟩,
    pw_accounts_code g s ht, fun M => pw_q_accounts_code g M s ht, pw_probe_code g s, fun M => pw_q_probe_code g M s,
    (pw_probe_code g s).refilled, fun M => (pw_q_probe_code g M s).refilled, (k Final.Rom).2.2, Probe.drawn,
    fun M N => ⟨(k M).1, (k M).2.1, fun l =>
      ⟨LimitPlay.rogue_limited_code _ N l.spec _ l.empty _ _ _ _ (Harden.binding_linear _),
      LimitPlay.rogue_limited_code _ N l.spec _ l.empty _ _ _ _ (Harden.denying_linear _),
      fun b => ⟨LimitBlind.oblivious_limited_code _ N l.spec _ _ _ _ l.empty b,
        fun _ h => LimitBlind.unveiled_limited_code _ N l.spec _ _ _ _ l.empty h b⟩⟩, AccountPlay.account_code _ N, ProbePlay.probe_code _ N⟩⟩
  exact ⟨blinds l _ _ (a l).1, fun hv => LimitPlay.undenied _ _ _ _ _ _ l.spec l.empty ((a l).2 hv).1,
    fun M => ⟨blinds l _ _ (b l M).1, fun hv => LimitPlay.undenied _ _ _ _ _ _ l.spec l.empty ((b l M).2 hv)⟩⟩

end Sylvanite.Claim
