import Sylvanite.Spec.Claims.Tokens
import Sylvanite.Spec.Tokens.Keccak
import Sylvanite.Spec.Tokens.InForce
import Sylvanite.Spec.Tokens.Client
import Sylvanite.Spec.Tokens.DeskFeeds
import Sylvanite.Spec.Tokens.DeskKinds
import Sylvanite.Spec.Tokens.DeskLead
/-!
Privacy Pass tokens: code/tokens on api.rs. `tok` is about the messages of the engine (engine.rs) and of issuer and origin
(serve.rs), and `desk` is about the token client (desk.rs, which wraps the engine) over time. A client keeps tokens in a
wallet, one batch for each cell (a set of sites that share tokens). A refill fetches a cell's batch for the next period, and
a visit presents one token; each operation runs on an object. A lease is the time for which a refill excludes others, a
window is the time for which a copy of the list of keys may be used, and a name is the number by which the adversary
addresses a client.

`k` is the token type of the suite `s`. ε_cl(Q) is `Numbers.client` for Q sessions, and ε_mac = h/2^256 + Q/2^448 is the term
for forging the MAC under which a client stores a key, where h bounds the hash calls of the adversary and of the clients'
steps. In the QROM `Numbers.qtries`, `Numbers.qsessions` and `MacRom.qErr` take the place of R p_max, ε_cl and h/2^256. R is
the number of stores ever set up times the largest daily limit on failures times the days of the game, which are spans of
86400 − skew seconds with 3000 + 2 slack ≤ skew ≤ 3600. The counts at which the bounds become vacuous are in SOUNDNESS.md,
"Where the bounds end".

Conditions and limits of both claims.
- The games have no traces, so nothing is claimed against an adversary that times issuer, origin or client. There is no form
  over Keccak-f, except that the statement on double spending holds for any hash function. Transport is outside the models.
  The time of reductions and of the finder of SHA-256 collisions is not bounded.
- The code runs over the scheme `Plain`; the library reaches the scheme through the untranslated `Dispatch`.
- Origins with one type, issuer and origin_info share one store of spent tokens with one writer. It is durable and never
  lost, restored or created again (SpentMemory is not such a store).
- A client's wallet is secret and never rolled back, its counts of failures are intact, it has one type, and its clock goes
  back by at most slack seconds. The host raises a count within slack seconds of being asked. A store is one set of records
  (device, issuer, type, period, cells), so each new setting or wipe adds to R.

Conditions and limits of `tok`.
- Each step counts as a session, with over 2^30 hash calls in T. T also includes R (except where origin_info is hidden) and
  2^31 for each token revealed.
- The panics of the servers' game are those of a post to the issuer, a redemption and a restart of a store. `Challenges` and
  `TestsReturn` cover the origin's offer and the tests of settings and media types, and `correct` the calls of the OPRF.
- The clients' games cover the messages of engine.rs, which never requests tokens on demand, and not whole client machines.
  Ideal tokens keep the challenge digest, key id and extensions that the code chose, so the games do not bound fingerprints
  in these fields. `Runs.BlindOk` and `Runs.ShowOk` state how machine.rs chooses them, and `desk` bounds what they reveal.
  The adversary knows which client takes each step. The two tokens of a pair have equal type, challenge, key id and
  extensions, and clients have used only one key with that id.
- The origin_info of refills is hidden among settings with equal lengths, order, extensions and pattern of shared cells, with
  no visit started, and only from an adversary that sees neither the names of records nor the creation of objects (`new`).
- Forgery counts accepted tokens against answers given at any time, so nothing says that a token for a fresh redemption
  context needs a later answer. Tokens under corrupted keys and tokens given away are not counted: an origin holds the PRF
  key and can forge. The adversary decides the quota.
- A token may be accepted again at one store after the end of its key was moved later.
- The honest run has one key, cell, request and wallet record, no redemption context, no fault, a quota that grants the
  request, one clock reading for the refill and one, in the next period, for the visits. Its setting may depend on the key's
  reference but not on the hash function. An operation that takes more than 20 steps counts as a failure. desk.rs refuses
  some such runs by its own rules. There is no form in the QROM.
- In the QROM the operations of the reductions on lists are counted without issuer, origin, stores and tables.
- `Keys.OneKey` is about directory::current alone, on copies from one publisher that runs mirror.rs with a true clock and
  keeps its state. A client selects its key less than a window after it received its copy, and the lead of its clock plus the
  time for which the copy was out of date on receipt is at most a day. Keys may differ if the later one starts between the
  readings, and a client may be left with no key, as can happen for the first key of a type. A client whose window is at most
  the publisher's finds that every version keeps the rules (`Keys.NoRefusal`); it tests size, syntax, date and address apart.
- `Keys.UpdatedSound` needs that the publisher's first version lists the type, that the lead of clocks plus the age of a copy
  is below a window plus a day, and that their lag is below a window. The lists are then common (`Keys.Common`): all readers
  select a selected key from its start for at least a window, unless it ends within the lag of their clocks.

Conditions and limits of `desk`: the host.
- The machine is desk.rs over a model of store, clock, generator and network; `Client` and `TokenClient` are not translated.
  The loop over requests for coins has no bound in the game; the claim states that no step asks more than 17 times.
- The untranslated code and the application are trusted with the loop over `desk::Io`; a store that only the client writes,
  set up once and empty, with atomic writes, none after the deadline and no process stopped inside one; one object for each
  visit, whose token is sent at once, once and to that site; which responses are answered (`answers`); the pass over the
  cells (`opens`), its order and the retries of forgetting; a uniform MAC key for the life of each store, at all clients or
  at none; and no issuance on demand at the same issuer.
- The application sets the schedule of refills, which must follow neither visits nor the store. The browser's timer meets
  this only in one page that always runs, on a device that stays online.

Conditions and limits of `desk`: settings, clocks and lists.
- All clients have the publisher's window, one period of a day or more, distinct cells and one setting for life.
- Clocks run ahead of the game's time by a fixed offset of at most d ≤ 3000 seconds, plus up to 300 at each reading. The
  publisher's clock runs ahead by a fixed L, with d + L < 82,500 and L + 3600 below the window, so clients may lag behind it.
- Lists are consistent (`Tok.Desk.Consistent`). This is proved for one list used for life, and for the versions, with true
  dates, of one history of a publisher that keeps its state and whose first version lists the type. Lists are unsigned, and
  the adversary picks among genuine files. A new history is not covered: an old key can return and fingerprint those who
  stored it.
- Clients that carry different files look alike only if, in addition, all files are short, parse and keep the rules at the
  window (`Feed.Lawful`), as in both sources, and only while both files are in date (`InDate`). A build that is not updated
  stops refilling about a window after the date of its file and has no tokens a period later, which dates it.

Conditions and limits of `desk`: leakage.
- Besides settings, list and open objects, the ideal client keeps the offset of its clock, a bit for whether the key is
  stored, a lease, the cells tried, and the counts of tokens for two periods. The simulator is given settings, cell, object
  and start, and not the client's name.
- What the ideal client leaks is conceded (`Tok.Desk.bit`, `Job.start`). Issuer or network set a bit for each cell and
  period, so they can serve or refuse one client alone, and the network can stop refills. Sites that share a cell write and
  read its count, which carries up to cells · log2(1 + batch) bits from site to site in a period. Visits whose read and write
  overlap reveal that they belong to one client; the library makes them wait, which turns the bit into a delay. A refill
  reveals whether its cell was tried, whether the key is stored, and whether another refill that began in the last 65 minutes
  is at work or was interrupted. At a site that links a returning user's visits by other means, these bits identify the
  client over repeated visits.
- The offset lasts. It shows only at starts within d + 300 seconds before four times of a period, where clocks can disagree
  on the period (a turn, which includes the first 300 seconds of a period) or on whether a refill may start.
- Forgetting bars the tokens requested before it, and keeps the cells tried, the key bit and the lease.

Conditions and limits of `desk`: exchange.
- Exchanges need settings that are equal in every field, addresses and origins included, and are made away from turns. Visits
  in the current period are exchanged at counts that agree up to the number of visits allowed; refills and later periods at
  equal cells tried, key bit, lease and next counts.
- An exchange drops the open objects of both names (one for visits keeps refills). Until the period ends the names do not
  forget, reveal their state or start a visit at a turn. `single` is one refill of one cell with everything else frozen.
- After an exchange for refills and later periods between unequal offsets, a name and each later partner in such an exchange
  hide their state, start no visit at a turn and start no refill where clocks can disagree on it, for the rest of the game. At
  the largest d, a browser page with a small offset whose timer keeps running starts a refill at such a time in nearly every
  period, and the exchange then no longer covers it.
- The adversary picks all times, faults and jitter, and they follow an exchanged name; in use the timer and the device set
  them, and they can link a client's actions. The example issuer knows its clients at requests.
- At one time there are at most (1 + batch)^cells classes for visits, all cells compared, and, away from turns and apart from
  lease and offset, 2 · 3^cells for the rest. Leases and offsets multiply these by up to 4202 and 3001, and only offset and
  key bit outlast two idle periods. This bounds the number of classes and, from below, the largest one. It says nothing once
  it reaches the number of clients, and the issuer can make a class of one. `Anonymous` ends at the first token taken.

Conditions and limits of `desk`: counts and exclusions.
- A reply counts as 18 sessions and a start as one, below 2^63 in all, each with 2^40 in T and over 2^31 hash calls. T also
  includes R.
- Not covered are honest runs, time within a step, addresses, headers and browser state, loss, damage or rollback of records,
  a type that a later list adds, and the start of a source, when the publisher can leave the first key to a few clients.

Weakened schemes, stores and clients lose these games in Witness/Tokens and Witness/TokDesk, where the weakened clients are
variants of a model over a toy OPRF. TokDesk/CodeRun.lean wins the exchange against the translated desk.rs over an interface
that accepts any response. Timing and untranslated code have no such attack in Lean.
-/
namespace Sylvanite.Claim
open ENNReal Aeneas Aeneas.Std Final Impl Impl.Tok sylvanite_core

/-- The probability that a server panics, or that more tokens are accepted under an uncorrupted key than were issued or given
away, is at most the OPRF's bound on forgery with all calls. A token accepted twice gives a collision of SHA-256, unless the
end of its key was moved later. Requests and tokens are within R p_max + 3 ε_cl(Q) + n ε_mac of ideal ones, where Q counts
the clients' steps, n the MAC keys, and ε_mac bounds forgery of the MAC on a stored key; the order of two tokens of one type,
challenge, key and extensions is hidden at twice that, and the origin_info of refills at 2 (ε_cl(Q) + n ε_mac). An honest
refill and its visits fail only with small probability. An origin whose settings pass their test passes a token on to
verification, with the token's own extensions, exactly if it has the origin's type and listed extensions, names a valid key
of that type and answers the challenge of this period or the last; the token reaches the store of spent tokens exactly if the
OPRF then confirms it. A client accepts a list exactly if it is at most a window old, parses and passes directory::shipped; an
accepted list keeps the rules, and the client selects the newest key of its type that has started, if that key is valid. A
publisher's check requires notice for new keys of known types and lets no key go before its end. Recent copies of one
publisher's list select the same key, if any, unless a key starts between the readings; within bounds on the lead and lag of
clocks and the age of copies, its lists are common to all readers (`Keys.Common`) if its first version lists the type. Under
any events a client blinds and posts only in a refill, under the current key that it validated or loaded and after raising
its count of failures; a refill posts at most once, and only the requests that it blinded; the client contacts only the
configured addresses, and presents only a token from its wallet for a challenge that allows the site.
About: source, in a model of the host. Model: ROM, QROM, standard. -/
theorem tok :
    (∀ s : SuiteId, let S := s.row; let Q := s.q; let id := S.rust.id
      (S.verifiable → ∃ k, IsType S.C.id k) ∧ ∀ k, IsType S.C.id k →
      -- random oracle; honest runs
      Ships S.D id k S.plain ∧ Visits S.D id k (1 / 2 ^ (S.blindBits - 1)) ∧
      -- quantum random oracle: clients, unlinking and tokens accepted twice, then forgery with reductions on lists
      (∀ M, QShips S.D id k S.plain M 12 ∧ ∀ pk π, Tok.QListsShip k S.plain Q.g M S.D id (Q.pair pk π Code.noAttempt)) ∧
      -- any hash function
      OnceAlways S.D id k) ∧
    -- the origin's challenges and tests; calls that return
    (Challenges ∧ InForce ∧ Admission ∧ TestsReturn ∧ MirrorReturns) ∧
    -- lists of keys; `s` bounds the lead of clocks and `g` the age of copies on receipt, in seconds
    (open Tok.Keys in Selection ∧ Listed ∧ MirrorRules ∧ NoRefusal ∧ (∀ s g, s + g ≤ 86400 → OneKey s g) ∧ UpdatedSound) ∧
    -- the client's machine under any events: what precedes a request, its body, one try, addresses, tokens presented, sites
    open Tok.Runs in BlindOk ∧ PostOk ∧ OneTry ∧ Silent ∧ UrlOk ∧ ShowOk ∧ SiteRule :=
  sorry

/-- If all clients read consistent lists of keys (`Tok.Desk.Consistent`), the token client desk.rs is, in visits, refills and
forgetting, within ε_desk of the ideal client of Spec/Tokens/DeskIdeal.lean, which keeps a finite state beside its open
objects and whose simulator is not told the client's name. Here ε_desk is R p_max + 4 ε_cl(Q) + ε_cl(0) + (stores + 1) ε_mac.
Away from the times at which clocks can disagree, clients with equal settings and equal state for visits, or for refills and
later periods, can be exchanged at a loss of 2 ε_desk; if all list files keep the rules (`Feed.Lawful`), this holds also
when each client carries its own file in date. One bundled list and the versions of one honest publisher meet both
hypotheses, and the calls that open, start and resume an operation of desk.rs do not panic.
About: source, over a model of store, clock and network. Model: ROM, QROM. -/
theorem desk :
    (∀ (s : SuiteId) k, let S := s.row; IsType S.C.id k →
      TokensInd S.D S.rust.id k S.plain ∧ ∀ M, TokensQInd S.D S.rust.id k S.plain M 12) ∧
    -- The ideal client, for every simulator: keys, anonymity sets, numbers of states, what lasts, tries, forgetting, late objects, the offset.
    (∀ {Q R} {M : Model Q R} {G RG Λ} (F : Tok.Desk.Feed Λ) l D P k (Y : Tok.Desk.Simulation M G RG) w o, 86400 ≤ P → open Tok.Desk in
      (OneKey F l D P k Y w o ∧ Anonymous F l D P k Y ∧ Crowds F l D P k Y ∧ Counted F l D P k Y ∧ Lasts F l D P k Y ∧
        OneTry F l D P k Y ∧ Forgets F l D P k Y ∧ Expires F l D P k Y) ∧
      Finite Mem ∧ StartReads P ∧ StartBlind D P ∧ OpensBlind D P ∧ GoBlind F l D P k ∧ LeadShows P) ∧
    -- With its own simulator: tokens reported were added, and a request follows the mark.
    (∀ {Q R} {M : Model Q R} {Leak Dev Λ} (F : Tok.Desk.Feed Λ) l D P k ok code (one : Dev) short, open Tok.Desk in
      let Y := simulation l D P k ok code one short M Leak; Reports F l D P k Y ∧ Posts F l D P k Y) ∧
    -- The hypotheses are met by one list for life, and by dated versions of one history that a publisher checks with mirror.rs at the
    -- clients' window, its clock L ahead; under them, within a period all files in date give the same key and address.
    Tok.Desk.OneListSound ∧ Tok.Desk.PublishedSound ∧ Tok.Desk.LawfulAlike ∧ Tok.Desk.Dates ∧
    -- No step asks for coins more than 17 times.
    (∀ {T K St Sk E} (I : sylvanite_core.scheme.Scheme T K St Sk E) code k [sylvanite_core.Hasher] [Tok.Ind.Secrets], Tok.Desk.Rounds k I code) ∧
    -- At the scheme of the game, `open`, `start`, `resume` and `inner` of desk.rs do not panic.
    ∀ O [Hashing O] code k [Tok.Ind.Secrets], Tok.Desk.Returns k Impl.Scheme.plain code :=
  sorry

end Sylvanite.Claim
