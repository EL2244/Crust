import Sylvanite.Spec.Claims.Hardening
import Sylvanite.Spec.Forms.PasswordsAccounts
import Sylvanite.Spec.Forms.PasswordsIndWebProbe
import Sylvanite.Spec.Forms.PasswordsPorterSealed
import Sylvanite.Spec.Lemmas.Math.Passwords.Aided.Kit
import Sylvanite.Spec.Code.Pw.Shim
import Sylvanite.Spec.Code.Pw.YardSealedOff
import Sylvanite.Spec.Code.Pw.YardArgon
import Sylvanite.Spec.Code.Pw.YardKept
import Sylvanite.Spec.Passwords.WebDrawn
import Sylvanite.Spec.Passwords.ArgonThief
import Sylvanite.Spec.Code.Pw.YardLive
import Sylvanite.Spec.Code.Pw.PorterRules
import Sylvanite.Spec.Code.Pw.YardQuota
import Sylvanite.Spec.Code.Pw.LimitMoreJoined
import Sylvanite.Spec.Code.Pw.WebProbeQuota
/-!
Password hardening: the web server (code/pw/src/porter.rs) and the service (harden.rs) over api.rs. P192T needs an authentic
channel to the service, and V192T also allows an open one. A login is any attempt with a name and a password. It may leave a
second step to run: a change of password, or a renewal of the record under a newer key or other costs of Argon2id. The
service keeps a quota for each tag, and each web server keeps a failure count (`Failures`) that limits rejected responses.

A record holds a key reference, a random handle, the costs and an envelope that seals a data key under the password; the
handle and the tenant (the service's customer) form the tag. A record is stale under an older key or other costs, and its key
is retired once it is off the web server's list. A conflict is a record that changed during a call. A wrong verdict denies
the right name and password, passes another or returns another data key.

In Spec/Passwords a login is a check, a renewal a move, a second step a `Renewal`, a failure count a ledger and a rejected
response an error; `g` and `p` are q_G and p_G (`n` and `p` in the statement below, where `g` holds the hash layer, Argon2id
and the shapes of keys). The games `Yard` have the whole web server, and the games `Raid` only the steps with the hidden
password and the guesses at its records. The terms `o` and `v` are ε_uc in its plain and its verifiable form, and `romTwin`,
`romErr` and `slip` are the paper's ε_tw, ε_st and ε_bind. The counts at which the bounds become vacuous are in SOUNDNESS.md,
"Where the bounds end".

Conditions and limits of both claims.
- Setting. All keys of a game belong to one suite and are made or validated in the game. There are no traces, no Keccak-f and
  no code/sylvanite. Oversized calls are refused; for exchange and for the existence of a record none may be made. A login on
  a record under a retired key (`Retired`) is read as a denial, and the library is trusted to report it as one.
- Argon2id is any fixed function, except where it is said to be random. Reductions are bounded in queries, not in time.
- Faults. A fault of the failure count, the store, the generator or Argon2id is a call that reports failure; a read of the
  store may also return an empty record, and a write may land and report failure. Except behind honest counts, the adversary
  also chooses the numbers that the failure count returns. Biased coins and wrong values of Argon2id are not modelled.
- Honest failure counts. Where a part is stated behind honest counts, steps run in turn, a count is a plain map that does not
  fail and has the whole limit available at the start, and a clock that goes back excuses a refusal. The library overlaps
  steps and clamps an entry when it reads it.
- Controls. The adversaries that win weakened games (Witness/Passwords, Witness/Pw*) play toy schemes on the specification.
  On the code, an adversary that only draws the password and guesses meets the premises of the three bounds on naming
  (online, offline, Argon2id random) and comes within 2^-150 of each (Witness/PwBlindGuess.lean). For adversaries that call
  the code, the terms of the assumptions are not evaluated.

Conditions and limits of `harden`: the games.
- Adversary. It is classical. One password is hidden, drawn from a distribution on strings below 2^20 bytes that the
  adversary chooses, and all other passwords are the adversary's. The web server has one tenant, and the adversary picks its
  faults. Blind, Finalize and the service do not fail, and the service's calls run in turn.
- Guesses. A guess is a try, that is a login with another password on a record of the hidden one whose response is not
  rejected, or any other distinct request, answered under a key and tag that are exposed before or after it, that the web server
  did not make for the hidden password. p_G bounds the mass of any q_G + 1 passwords for naming, and of any q_G for forging and for data
  keys. The game counts the guesses, and only `Thrifty` and `Drained` relate their number to the quota.
- Exposure. A key and tag are exposed by the theft of a record made with the hidden password, or by a login with that
  password on a planted record (a copy of a stolen one included), on a record stored with another password, or on a record
  under a retired key, which exposes the current key.
- Online and offline. Online, nothing is claimed if the adversary ever holds an exposed key. Offline, from the corruption of
  a key that is exposed before or afterwards, each hash query is a guess and each answer to any user counts as two. The
  offline bounds also hold under the online count.
- Lapses. Nothing is claimed once an exposed key is one that the adversary planted, or once the adversary has answered, under
  a key that it holds, a login that exposes this key, or a step that wrote a record of the hidden password which is later
  stolen. On the open channel an answer under a key of the service causes no lapse.
- Forgery. It is the first success of the hidden password on a planted record or on one stored with another password, unless
  that record was stolen under the same name. A success on an older record put back unread, or with a password of the
  adversary's, is no forgery. Naming the password after a forgery is no win; the sum of the two bounds covers it if the count
  of guesses, which can fall, stays within q_G in the whole run (argued).
- Data keys. The tested keys are drawn for the hidden password under a set of names fixed in advance. Nothing is claimed from
  the first forgery on, when drawn keys repeat, or once a tested key moves to, or comes out under, another password. Every
  change away from the hidden password is such a move, since no second password is secret.
- Argon2id as a random function. It is random at any set of costs and any fixed function at other costs; settings, planted
  records and the adversary's calls with other costs are refused. Offline, each call of the adversary at costs in the set is
  a guess and each answer still counts as two; hash queries are not guesses, but count in the terms. Time and memory are not
  modelled, and data keys are not covered.
- Not covered: the second quota table that the library keeps for renewals, the store's comparison (the adversary decides
  whether the store still holds a call's record) and the theft of a waiting second step.

Conditions and limits of `harden`: the terms.
- Reductions. ε_srv has the factor Λ for each key. Online the terms are taken at the explicit adversaries `thief` and `swap`,
  with Argon2id random at `thiefA`, and ε_bind is added (twice for data keys); offline and for verdicts they are taken at the
  game itself. The reductions sample the distribution of the password, test the bound on its lengths and evaluate Argon2id
  and the set of tested names, all of which must be cheap.
- Counts. The calls of all users count. Online and with Argon2id random, each call with another password and each second step
  is charged 2^39 hash queries. For q calls that start or answer a step, the plain term multiplies hash queries by 2^9 (2q +
  1), and the points at which the PRF is queried grow with that product.
- The verifiable term multiplies hash queries by 2^9 and adds 2q p_max, in each world for data keys. Behind honest failure
  counts this is capped at p_max for each rejected response that the counts allow, for verdicts and for the offline bounds.
  The online bounds and those with Argon2id random have no cap.

Conditions and limits of `harden`: verdicts, rules, quota and the honest run.
- Judged: a wrong verdict, the rejection of an answer of the service, a last step that fails although the service answered
  and nothing failed at the host, and a first step that gives a verdict or blames a host or store that works. Behind honest
  failure counts, a step that a count refuses without an excuse is judged too.
- Answers. The verifiable term judges any answer. The plain term judges only records stored on the service's answers, and an
  answer of the adversary can cause a denial without raising the failure count.
- Not judged: a step that fails on a fault of the store, generator, Argon2id or count; other errors of first steps; a service
  that does not answer, or an adversary whose answers use up the web server's one count; retired keys; conflicts; an
  enrolment over a record; a password replaced since the call began (that the old password stops passing is argued); a first
  write reported as failed; records that the web server did not store.
- Rules (Spec/Passwords/PorterRules). Every enrolment and every second step begins under the current key and costs, and a
  record is written only on an answer and over the record on which its call began. The key, the costs and, in a renewal, the
  handle of a new record are judged, not its envelope.
- Quota for one password. Count the enrolments with the hidden password, the changes to it and its tries on a record that
  the web server never stored with it; renewals count nothing, and a change that does both of the last two counts twice. In
  a window of time the service evaluates under the exposed tags at most this count times what one tag is allowed. Other
  tags are not counted, and a key that the adversary holds needs no evaluation. If the requests that count as guesses
  are evaluated in the window, nothing has lapsed and the adversary holds no exposed key, then for naming q_G is at most that
  product plus the tries at the web server.
- Quota for each tag. It is stated for calls of harden.rs and limit.rs, not porter.rs.
- Both quotas count the evaluations that return, in one process with one table that never forgets; dropping entries that have
  refilled changes nothing while the clock does not go back (`swept_eq`). The library runs the calls under one handle in
  turn, and calls under other handles share only the room in table and cache, which the games leave to the adversary. In the
  library a tag also has the table for renewals, and a clock that jumps ahead, or is set back by more than an hour, forgives
  charges.
- The honest run has new keys, an idle service, empty caches, room in quota and failure count, clocks that do not go back, no
  fault, no other caller and inputs fixed before the oracle.

Conditions and limits of `hidden`: the service alone.
- The service holds no record and does not call the web server. The game itself calls the steps of harden.rs and limit.rs.
  porter.rs is not covered, and the game has no login on a record under a retired key.
- A login under a name without a record uses a handle derived from the web server's decoy secret. Such names are hidden only
  while that secret is; passwords are hidden even if it is known. Data keys are those that the caller passes, and drawn keys
  come under `harden` only.
- The failure counts are honest, and R is the number of rejected responses that they allow in all. A step that a count
  refuses is no denial, so wrong answers can stop logins.

Conditions and limits of `hidden`: accounts.
- Classes. A class of inputs fixes the step from which steps count as recent and the passwords that may be used. An account
  is told the passwords that its user supplies unseen, and its life is cut into eras at each login that leaves a password to
  set.
- Leakage. The simulator (`Account.actor`) receives the inputs, with names and passwords given in the clear, and keeps them
  out of its messages. A handle is the pseudonym of its account until the next change of password, across renewals too. The
  leakage holds the recent steps, the account's state without older step numbers, which passwords are short enough, and which
  tried passwords equal one that the class may set, that was offered in these steps or that is left to set, so for a class that may try all strings it holds the password.
  Untried names and passwords stay hidden. The game reveals no record and no data key, and a data key that a change keeps
  shows neither in messages nor in verdicts.
- Like accounts. Take accounts that have a name, were told the same passwords and have the same one left to set. If they have
  no recent step, no era begun and no renewal pending, their leakage takes at most 6 values.
- Exchange. The steps of an account in use are linked by its handle. Only accounts never enrolled or with a change pending
  can be exchanged; they are then reached by an alias only and told no new password. Unlinkability across changes is not
  claimed: accounts with a change pending can be exchanged only if the caller delays and shuffles changes, which the library
  does not do. A malicious service defeats both kinds of exchange at no cost.
- Verdicts. A verdict is hidden only if reads of the store are not seen and nothing that caller or user does next depends on
  it, such as a retry or a renewal (the example client renews at once). The game, not the code, masks the verdict of such a
  login.
- Host. An account has one second step at a time. The decoy secret is uniform, stays secret and is never lost, there is no restart, the
  adversary writes the entries of the failure count, and time is not modelled.

Conditions and limits of `hidden`: existence of a record.
- The game concerns accounts that nobody logs in to, under names that no call has used. It refuses the calls that reveal the
  record: enrolment, deletion, empty reads, answers while reads fail, and calls while the record's key is live but no longer
  current.
- The probability that a login passes, taken in the world with the record, is not bounded here, and a conflict counts as a
  pass. Blinding is not used.
- In the first form the adversary is the service and holds nothing under the handle. Nothing is hidden from a service that
  answered under the handle or whose journal, which records a hash of each handle, is read.
- An honest service has charged the handle for the call that set the password. The second form (`Refilled`) puts its quota
  between the adversary and the game, and makes calls on the name wait until that charge has refilled: at the default rates
  2.4 hours in V192T and 4.8 in P192T. Until then the refusals of the service show the record to whoever sees them, after
  about ten tries, or after one while the table is full (Witness/PwProbeQuota). The adversary says when the table is full, so
  the number of its entries is not modelled, and neither is the cache of answers. A full table holds no entry that has
  refilled; the library drops such entries at most once a minute.
- Time is not modelled. porter.rs branches on whether a record exists, and a login runs at the costs in its record, so older
  costs reveal the record through time.
-/
namespace Sylvanite.Claim
open Final Final.Uc Suites Pw Impl Impl.Pw Impl.Code Quantum Headline ENNReal
set_option maxRecDepth 8000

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
    (g.Shipped S.rust.id → (∀ sk, ∃ x, X.shapes (X.S.ref sk) = some x ∧ x.verifiable = S.verifiable) ∧ Carries X) :=
  sorry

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
      ∀ b j, X.Same N (ProbePlay.onProbe X b j) (Probe.probing X.shapes b j) :=
  sorry

end Sylvanite.Claim
