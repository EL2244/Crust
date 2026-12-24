import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Tokens
import Sylvanite.Proof.HeadlineTokensQLists
import Sylvanite.Proof.HeadlineTokensKeccak
import Sylvanite.Proof.HeadlineTokensChoice
import Sylvanite.Proof.Impl.Tokens.InForce
import Sylvanite.Proof.Impl.Tokens.ClientLocal
import Sylvanite.Proof.HeadlineTokensDesk
import Sylvanite.Proof.HeadlineTokensDeskKinds
import Sylvanite.Proof.HeadlineTokensDeskFeeds
import Sylvanite.Proof.Impl.Tokens.DeskEnds
namespace Sylvanite.Claim
open ENNReal Aeneas Aeneas.Std Final Impl Impl.Tok sylvanite_core Headline
set_option maxRecDepth 8000

private theorem types (s : SuiteId) : (s.verifiable → IsType s.C.id s.kind) ∧ ∀ k, IsType s.C.id k → s.verifiable ∧ k = s.kind := by
  cases s
  · exact ⟨nofun, fun k h => by exact (nomatch (show none = some k from h))⟩
  all_goals exact ⟨fun _ => rfl, fun k h => ⟨rfl, Option.some.inj (h.symm.trans rfl)⟩⟩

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
    open Tok.Runs in BlindOk ∧ PostOk ∧ OneTry ∧ Silent ∧ UrlOk ∧ ShowOk ∧ SiteRule := by
  refine ⟨fun s => ⟨fun v => ⟨_, (types s).1 v⟩, fun k h => ?_⟩, ⟨challenges, in_force, admission, tests_return, mirror_returns⟩,
    ⟨selection, listed, mirror_rules, no_refusal, fun _ _ => tokens_one_key, updated_sound⟩, Cl.rust_blindOk, Cl.rust_postOk,
    Cl.rust_oneTry, Cl.rust_silent, Cl.rust_urlOk, Cl.rust_showOk, fun a b h => WP.spec_imp_exists (Cl.c_allows a b h)⟩
  obtain ⟨v, rfl⟩ := (types s).2 k h
  exact ⟨s.tokens_shipped v, s.tokens_correct v,
    fun M => ⟨s.q_tokens_shipped v M, fun pk π => (s.q_tokens_red v pk π M).2.2.1⟩, s.tokens_once v⟩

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
    ∀ O [Hashing O] code k [Tok.Ind.Secrets], Tok.Desk.Returns k Impl.Scheme.plain code := by
  refine ⟨fun s k => ?_, fun F l D P k Y w o h => ⟨tokens_desk_kinds F l D P k Y w o h, tokens_desk_lead F l D P k h⟩,
    fun F l D P k ok code one short => tokens_desk_reports F l D P k ok code one short, tokens_feeds.1, tokens_feeds.2.1, tokens_feeds.2.2.1, tokens_feeds.2.2.2,
    fun _ _ _ _ _ => Tok.Desk.rounds, fun _ _ _ _ _ => Tok.Desk.returns_plain⟩
  intro _ h
  obtain ⟨v, rfl⟩ := (types s).2 k h
  exact ⟨s.tokens_ind v, s.q_tokens_ind v⟩

end Sylvanite.Claim
