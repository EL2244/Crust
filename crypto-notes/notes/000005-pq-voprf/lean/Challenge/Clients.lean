import Sylvanite.Spec.Claims.Suite
import Sylvanite.Spec.Traced.Final.IndDefs
import Sylvanite.Spec.Ind.ShippedClaims
/-!
Client programs: games in which the adversary controls the servers, drives many clients and sees all that they send, and in
which its view is simulated from a listed leakage (Spec/Ind/Machine.lean). `ind` is a rule for any client machine and
`client` is about the library's client; the two share a lemma, and `client` does not follow from `ind`.

ε_cl(Q) is `Numbers.client` (QROM: `Numbers.qsessions`) for Q sessions, with traces at 2 ε_ses (QROM: 32 ε_ses). p_max is
2^-`Row.e`, and R p_max is `Numbers.qtries` in the QROM. ε_tie is `δ` of `Ind.Tied`. T bounds the hash calls and includes R
where outputs are revealed; N counts the calls of the permutation, 2^57 for each call of api.rs. The counts at which the
bounds become vacuous are in SOUNDNESS.md, "Where the bounds end".

Conditions and limits of both claims.
- They hide what the leakage omits at one step, and nothing more.
- Revealed outputs need a verifiable suite and clients that stop after R rejected responses in total. The bound on exchange
  is then vacuous once R p_max reaches 1/2.
- Each key that is validated or loaded counts as hash queries (`Count.light`), which enter squared in the QROM.
- The models leave out time, memory, transport, copies of a process, clock errors, the fetching of keys, and the choice of
  the tag and the moment of a request.

Conditions and limits of `ind`.
- Machine and simulator are classical, and there are no other clients. Clients call api.rs as `Scheme.clients` does: one
  suite, fresh coins, short keys only under validated references, no `shorten` or `erase`.
- The blind core `Ind.core` is the interface of the clients with simulated clients behind it. It reveals keys, tags, input
  lengths and whether each response is accepted. Its traces are those of loading public keys and those that the simulated
  clients make without the inputs. It also reveals the deviations by which a server alters accepted outputs, except in its
  exact form, which is used where outputs are revealed. The laws of its simulated clients that a proof of a tie may use are
  part of the claim (`Blinding.laws`).
- A tie (`Ind.Tied`) is the hypothesis that machine and simulator are within ε_tie over the core under every fixed hash
  function, so a client that hides a secret by hashing it has none.
- The work of the simulator is not bounded, so a leakage gives away all that it determines: a client that sends its secret is
  tied at no loss to a leakage that holds an injective function of it.
- The adversary names a class for each input, and the class fixes what the step may leak. An exchange takes place in one
  class and refuses the inputs that neither this class nor a class apart from it admits. It covers a server only if these
  classes admit every input that the server can cause (Witness/IndRule.lean).
- Persistent fingerprints are not bounded: a single class whose leakage is one bit can reveal an identifier of any length
  (Witness/IndMarks.lean).
- The counts bound the adversary and the clients together, and T includes 2^23 hash calls for the trace of each key that is
  validated or loaded. The form over Keccak-f adds N²/2^512 and is classical only.

Conditions and limits of `client`.
- A client opens objects, each under one key, and runs sessions (jobs) on them. Its stored record counts the rejected
  responses of a period up to a limit, and one object adds at most a burst to that count.
- Untranslated code, store and user are a model (`Ind.Shipped.real`), without traces and without Keccak-f. A panic of
  holder.rs counts in the distance, since the simulator answers every call on an open object.
- All clients face one server with one suite and one configuration (limit at most 1024, burst at most the limit). A record
  shared between suites, as SPEC 10.4 asks and the library does, is not covered. All clients read one list of references,
  which the adversary fills and replaces; a trusted list holds validated keys only.
- The record is secret, written atomically, and never rolled back or erased. Names of objects and jobs are used once until
  the next `stop`, and the clock does not go back. Each call is atomic; the library locks Finalize only, so with the count one
  below the limit a Blind can see it raised while another object tests a response.
- The simulator receives the list, the calls on open objects (job, tag, response), the faults of store and generator, which
  the adversary picks, and `Ind.Shipped.Ideal.see`: the number of the object, its key, the input lengths, whether the count
  is below the limit and whether a new period has begun. The number links all calls on one object. It does not name the
  client.
- The count of rejected responses has limit + 1 values. It rises only when a response or the store fails. The adversary opens
  any number of objects.
- A game has one exchange, of one new object. It couples the two clocks and needs both counts below limit − burst (never the
  case for burst = limit). The faults of the store follow the object, so a device whose own store fails is not hidden.
- After the exchange all other calls run under the clients' names. The game refuses `stop`, reading the two clients' state,
  and any Finalize on another object that could bring a count, without what the exchanged object adds, to limit − burst in
  the period, since a server that does so links the clients.
- Outputs of exchanged jobs are revealed only for both clients together, once both are accepted under one key and tag.
- Verdicts on responses are always shown, and simulated without the inputs. Where outputs are not revealed, nothing is
  claimed about outputs, or that an accepted response is correct.
- R = limit × clients × (periods + 1). The counts are of the adversary's queries (`Ind.Shipped.calls`), with 2^30 more hash
  calls for each query that validates or loads a key.

Broken toy OPRFs (Witness/IndCore.lean) and weakened variants of the ideal client over a toy core (IndShippedWeak.lean,
IndShippedGame.lean) lose these games.
-/
namespace Sylvanite.Claim
open Ind Impl.Code

/-- Any program that calls the clients of api.rs, with their traces, is within ε_cl(Q) + ε_cl(0) of its run over simulated
clients (`Ind.core`), for Q sessions. If a classical client machine over simulated clients is within ε_tie, under every hash
function, of a simulator that sees only its leakage, then over api.rs it is within ε_tie + ε_cl(Q) + ε_cl(0) of that
simulator, and clients with equal leakage can be exchanged at twice that loss. If the machine reveals outputs, the suite must
be verifiable, the clients must stop after R rejected responses in total, and R p_max is added to the distance, so 2 R p_max
to the loss of an exchange.
About: source. Model: ROM, QROM, Keccak-f. -/
theorem ind (s : SuiteId) {cx} (e : s.row.Loads cx) : let S := s.row; let c := 2 ^ 20
    (∀ [Leak.Dict], IndT Blinding S.traced S.verifiable S.D cx S.lo S.hi c) ∧
    (∀ [Leak.Dict] M, QIndT Blinding S.qtraced S.verifiable S.D cx S.lo S.hi c 12 M) ∧
    -- Keccak-f is a random permutation, and hash inputs fit in `l` blocks
    ∀ l, 2 ^ 17 ≤ l → IndP Blinding S.traced S.verifiable S.D cx S.lo S.hi c l :=
  sorry

/-- The library's client (code/bridge/src/holder.rs on api.rs) is within ε_cl(Q) + ε_cl(0) of the ideal client of
Spec/Ind/Shipped.lean, whose simulator is not given the inputs or the client's name. One new object with inputs of equal
lengths can be exchanged once between two clients at twice that loss, if their clocks are coupled, neither client stops, faults
of the store follow the object, and both counts of rejected responses, without what that object adds, are below limit − burst
and no Finalize on another object can bring them to it. If outputs are revealed, the suite must be verifiable and R p_max is
added to the distance, so 2 R p_max to the loss of an exchange, for R the sum of all limits over all periods; the outputs of
exchanged jobs are revealed only for both clients together, under one key and tag.
About: source, in a model of the untranslated code. Model: ROM, QROM. -/
theorem client (s : SuiteId) : let S := s.row
    Shipped.ShipsRom S.D S.rust.id S.verifiable S.plain ∧ ∀ M, Shipped.ShipsQrom S.D S.rust.id S.verifiable S.plain 12 M :=
  sorry

end Sylvanite.Claim
