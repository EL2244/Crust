import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Code
import Sylvanite.Spec.Claims.Calls
import Sylvanite.Spec.Claims.PwCalls
import Sylvanite.Spec.Code.Api
import Sylvanite.Spec.Code.SumDefs
import Sylvanite.Spec.Code.BridgeDefs
import Sylvanite.Spec.Code.SchemeDefs
import Sylvanite.Spec.Code.Pw.Suites
import Sylvanite.Spec.Code.Pw.Limit
import Sylvanite.Spec.Code.Final.OptionsSuites
import Sylvanite.Spec.Traced.MarksAll
import Sylvanite.Spec.Traced.Final.Claims
import Sylvanite.Spec.Traced.Final.Perm
import Sylvanite.Proof.Math.Numbers.Table
import Sylvanite.Proof.Impl.NumbersShape
import Sylvanite.Proof.Impl.Claims.Calls
import Sylvanite.Proof.Headline
import Sylvanite.Proof.HeadlineTrace
import Sylvanite.Proof.HeadlineKeccakTrace
import Sylvanite.Proof.HeadlineFault
import Sylvanite.Proof.HeadlineOptions
import Sylvanite.Proof.Impl.Api
import Sylvanite.Proof.Impl.Bridge
import Sylvanite.Proof.Impl.SchemePlain
import Sylvanite.Proof.Impl.Pw.Limit
import Sylvanite.Proof.Impl.Pw.Suites
import Sylvanite.Proof.Impl.NumbersPd
import Sylvanite.Proof.Leak.MarksAll
import Sylvanite.Proof.Impl.Claims.PwCalls
/-!
The code against the specification: functional correctness, constant time and faults in a server's key.

Conditions and limits of `correct`.
- Calls are made on objects that come from their constructors, under the conditions of each statement. Allocation succeeds
  and drops do nothing.
- scheme.rs and ops.rs (code/bridge) make stated calls of api.rs and return if the generator does. The browser module itself
  is untranslated. Of ops.rs it links only the table, `shape` and `free` (the rest is built for tests), and it reaches the
  OPRF through the clients that the claims `client` and `desk` cover.
- Of code/pw the claim covers the calls that `HardenCall` lists and the last steps of limit.rs, for a host whose generator
  and Argon2id always answer. What a refusal leaves in the quota table is not covered. The host over api.rs is a model,
  which treats a panic or a result of 2^20 bytes or more as a refusal; `Pw.Setting` rules both out on keys and states from
  the constructors.
- holder.rs, sum.rs, porter.rs and code/tokens are under other claims.
- Without traces the games hide the number of attempts. With traces the leakage of the specification is completed, by a
  program that may hash, from public and declassified values; deriving or shortening a key and handing it out on corruption
  show no trace.
- That the documents print the columns of the tables is checked by a tool.

Conditions and limits of `ct`.
- The list of calls is taken at the hash layer of sponge.rs. The stores, generator and host that the caller supplies are
  assumed to run in constant time in the same sense.
- For the calls outside api.rs the list states what is declassified (Spec/Traced/Says), in terms of values that the code
  computes and of what api.rs, functions of public input, the generator and the host for passwords declassify. The last is
  not bounded. Whether these values may be public is judged by reading.
- In code/pw, records, caches, tables and failure counts are public, and porter.rs branches on whether a record exists. The
  content of the cell with the decoy secret is hidden up to its length (`Drawer`). The host chooses what is public of its
  sessions and secret keys (`Host.state`, `Host.secret`).
- In code/tokens only MAC keys, nonces, authenticators and coins are hidden. Public are the settings, site, challenge, cell
  and clock, the names of records, and all records but the wallet (with the tag of the stored key, once it is read). Of a
  wallet, its length, version and count are public, and each token's type, key, extensions, end and match with the cell. A
  damaged wallet can reveal parts of its tokens. The field in which an origin receives a token is public.
- The calls are listed at the scheme `Plain`. The methods of scheme.rs occur only inside other calls, and calls on public
  values alone are not listed.
- The barriers of code/ct and `if_top_bit64`, a selection on a secret bit that ends every full reduction mod q, have no
  derived trace. Each is one step of fixed time, which assumes that the compiler makes no branch of it.
- No trace holds drops, boxes or addresses, and machine code is not covered.

Conditions and limits of `fault`.
- The claim is about one loaded server and its replies, not their timing.
- Faults are injected into the translated BlindEvaluate at its two comparisons and its two computations (Meta/Calls). The
  latch, which compares the checksum before and after each answer, is untranslated code and appears as a model. Callers of
  the core have no latch.
- The checksum adds stored numbers, each on its own: bytes of the encoded key, 32-bit limbs, 64-bit coefficients, halves of
  128-bit numbers. Changes of several that cancel in their sum, even within one machine word, are not covered, and a pair
  that passes the checksum can give away the key.
- Whether a reply is right or Fault may depend on the key.
- Double decryption and the checksum are joined for BlindEvaluate only; Evaluate and Verify are computed once.
- The sum over halted runs bounds the probability of an event, such as a forgery or the recovery of a key. It gives no bound
  on the advantage in guessing a bit.
- A fault in the code or constants of the program, or one that predates a load, is not detected and can give away further
  outputs or the key. Spec/Code/FaultDefs.lean and SumDefs.lean list the other faults that are not covered.
-/
namespace Sylvanite.Claim
open Aeneas Aeneas.Std sylvanite_core Final Impl
set_option maxRecDepth 8000

open Headline

/-- For every suite and every hash function, the entry points of the core, the functions of api.rs and the listed calls of
the other crates return without a panic, on objects from their constructors, and compute the programs of the specification.
The OPRF's games with real parties have the same outcome probabilities with api.rs as with the specification, and with traces
api.rs refines the specification call by call. The constants of the Rust suite and their digest are those of the theorems.
The suite's column in the table of bounds is correct as arithmetic. Its entry for one attempt bounds the distance of the view
of an attempt from a dummy view plus the chance that the client's norm test fails. Its entry for one session bounds the
cost of a session, beside terms in the number of hash calls, when clients are simulated over typed random oracles.
About: model, source. Model: any hash (ROM for the last part). -/
theorem correct (s : SuiteId) : let S := s.row
    (∀ O [Hashing O],
      (∃ cx, S.Loads cx) ∧
      -- the core
      (∃ (h : S.C.Fits) (f : Consts.ProofFits S.cl S.key), Verified S.rust S.C h f) ∧
      -- api.rs
      Api.Common ∧ Api.Verdict S.rust s.column.size ∧
      -- scheme.rs
      (Impl.Scheme.PlainMethods ∧ Impl.Scheme.Naming ∧ Impl.Scheme.Plain) ∧
      -- code/bridge, over any schemes, and over `Plain`
      (∀ {S K St Sk E R : Type} (I : scheme.Scheme S K St Sk E) (J : error.Rand R) (X : Type),
        Bridge.Codec ∧ Bridge.Handles X ∧ Bridge.Fresh I J ∧ Bridge.ClientOps I J X ∧ Bridge.ServerOps I J X ∧
          Bridge.System I J X ∧ (Bridge.SchemeEnds I → Bridge.ModuleEnds I J X)) ∧
      (∀ {R : Type} (J : error.Rand R) (X : Type), Bridge.ModuleEnds Impl.Scheme.plain J X) ∧
      -- code/pw, under contracts for the host
      (∀ {η K St SK α : Type} {I : sylvanite_pw.host.Host η K St SK} (H : Pw.HostSpec I) (p : Pw.Hon K St SK α)
        (x : Pw.Job η α), Pw.HardenCall H p x → H.Runs x p) ∧
      (∀ {η K St SK T : Type} {I : sylvanite_pw.host.Host η K St SK} (H : Pw.HostSpec I) {J : sylvanite_pw.limit.Ledger T}
        (S : Pw.LedgerSpec J) h l p (resp : Pw.Str), Pw.WaitingWf p →
        (∀ secret : Pw.Str, Pw.Small secret.val → Pw.Guards H S (sylvanite_pw.limit.enrolled I J h l p secret resp) h l 0 p
          (Pw.Harden.enrolled (Pw.waitingV p) (Pw.sV secret) (Pw.sV resp)) Pw.bV (·.length ≤ num(333 + digestBytes) + secret.length)) ∧
        ∀ stale, Pw.Guards H S (sylvanite_pw.limit.verified I J h l p stale resp) h l 0 p
          (Pw.Harden.verified (Pw.waitingV p) stale (Pw.sV resp)) Pw.openedV Pw.OpenedWf)) ∧
    -- a model host that calls api.rs with coins from a tape meets the contract; `X` holds what api.rs must meet for it
    (s = .P192T ∨ s = .V192T → ∀ g : Pw.Given, ∃ X : Pw.Setting, X.id = S.rust.id ∧ X.S = S.D.spec ∧
      X.hs = g.hs ∧ X.twice = g.twice ∧ X.hard = g.hard ∧ X.shape = g.shape ∧
      ∀ O, ∃ H : @Pw.HostSpec O (X.hs O) _ _ _ _ (X.host O),
        @Pw.HostSpec.ans O (X.hs O) _ _ _ _ _ H = (X.coins O).ans X.hard ∧
        @Pw.HostSpec.shape O (X.hs O) _ _ _ _ _ H = X.shapes) ∧
    -- games
    (∀ O (h : Hashing O) Good, @Code.ApiRefines O h S.rust.id (Code.spec S.D.W Good S.D.β)) ∧
    Code.Plays S.D S.rust.id ∧ Code.AllOptions S.D S.rust.id ∧
    -- SHAKE256 of sponge.rs
    (∀ twice, (Code.api S.D S.rust.id twice Hashing.shake).play S.D.good (fixed Hash.shakeBlock) =
      (S.D.spec.mapLeak Code.noAttempt).play S.D.good (fixed Hash.shakeBlock)) ∧
    (∀ cx, S.Loads cx → cx.s = S.rust ∧
      -- traces, over an oracle whose calls reveal lengths only; completing the trace of a request's check takes 2 ^ 20 hash calls
      (∀ [Leak.Dict], Code.TracedRefines S.D cx S.lo S.hi (2 ^ 20)) ∧
      -- traces, over the sponge: the code at Keccak-f and over any permutation
      ∀ m, Code.RefinesTraced S.D m cx S.lo S.hi (2 ^ 20) ∧ Code.ShipsTraced S.D cx.s.id m) ∧
    -- constants, and the suite's column of the table of bounds
    s.Same ∧ (S.tagged ↔ S.P.e ≠ 0) ∧ (S.verifiable ↔ S.P.nChk ≠ 0) ∧
    Impl.Numbers.Shape S.rust ∧ Impl.Numbers.PdOk S.rust ∧
    Sylvanite.Numbers.Holds S.C S.cl S.key s.column.privacy s.column.inputs s.column.shown ∧
    ∃ ok : S.cl.Ok, let Z := S.C.full S.cl S.key
      (∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ s.column.shown.leanAtt ∧
        Z.ViewHides (ok.sim (H := S.C.hashes)) S.D.Good ε₁ ∧ Z.ShortWhp ε₂) ∧
      Sylvanite.Numbers.Simulated Z (ok.sim (H := S.C.hashes)) S.D.Good s.column.shown.leanSes := by
  refine ⟨fun O _ => ⟨s.verified.imp fun _ h => h.1, ⟨_, _, s.verified⟩, Api.api_verified.1,
    ?_, Impl.Scheme.plain_verified, Bridge.bridge_verified, Bridge.module_plain,
    fun H _ _ => Pw.HardenCall.runs H,
    fun H _ S h l p r w => ⟨fun x => Pw.limit_enrolled H S h l p x r w, fun x => Pw.limit_verified H S h l p x r w⟩⟩, ?_,
    fun O h => @SuiteId.code O h s, s.apiSecure.1, s.options, s.shipped,
    fun _ e => ⟨(@SuiteId.lengths _ Hashing.shake _ s e).1, fun [_] => (s.apiTraced e).1, fun m => (s.perm_traced e m _ le_rfl).1⟩,
    s.same, by cases s <;> decide, by cases s <;> decide, s.shape, s.pd, ?_⟩
  · obtain ⟨-, a, b, c, d⟩ := Api.api_verified
    cases s
    exacts [a, b, c, d]
  · rintro (rfl | rfl) g
    exacts [⟨g.P192T, rfl, rfl, rfl, rfl, rfl, rfl, fun O => ⟨g.P192T.spec O, rfl, rfl⟩⟩,
      ⟨g.V192T, rfl, rfl, rfl, rfl, rfl, rfl, fun O => ⟨g.V192T.spec O, rfl, rfl⟩⟩]
  · cases s
    exacts [⟨Sylvanite.Numbers.table_P192T, _, Sylvanite.Numbers.tableLean_P192T⟩, ⟨Sylvanite.Numbers.table_V192, _, Sylvanite.Numbers.tableLean_V192⟩,
      ⟨Sylvanite.Numbers.table_V192T, _, Sylvanite.Numbers.tableLean_V192T⟩, ⟨Sylvanite.Numbers.table_B192, _, Sylvanite.Numbers.tableLean_B192⟩]

/-- For each listed call, the trace (branches, indices, allocations) of a run that returns is computed from the public view
of its arguments and the values that it declassifies. On keys and states that the code made or accepted, api.rs declassifies
only the values given to the adversary in the games with traces (again where a call is repeated), verdicts of comparisons,
the public key and what the verifiers of keys and requests declassify. On damaged keys the loaders declassify only verdicts
and the parts of the public key that follow from the stored bytes, and a server with double decryption whose two copies of
the decryption key differ declassifies that verdict and no response. For the other calls the list states what is declassified.
About: source. Model: standard. -/
theorem ct : (∀ c ∈ secretCalls, c.ConstantTime) ∧
    ∀ s : SuiteId, let S := s.row; ∃ (h : S.C.Fits) (f : Consts.ProofFits S.cl S.key),
      -- any layer whose traces declassify nothing and nest at most 8 deep
      (∀ O [Hashing O] d, LeakCode.Quiet d → LeakCode.Marked S.rust S.C h f d) ∧
      -- the layer of sponge.rs, also on damaged keys and faults
      letI := Hashing.shake
      LeakCode.Marked S.rust S.C h f Leak.Of.shake.tr ∧ LeakCode.MarkedAll S.rust S.C h f Leak.Of.shake.tr :=
  ⟨secretCalls_ct, fun s => ⟨_, _, fun _ _ _ => s.marked, s.shipped_marks, s.shipped_marksAll⟩⟩

/-- Let a loaded server use double decryption. After a lasting change of one stored copy of the decryption key, a reply of
BlindEvaluate follows from the time of the change, public values and the faultless reply; if one of the two computations of
the response to an accepted request is wrong, the reply is the faultless one or Fault. The checksum covers all that answers
read of the loaded key and its tables, and it changes with any one stored number among these. Behind a latch that compares
the checksum and halts the server at the first Fault, a client under such lasting changes and wrong computations sees the
replies of the faultless server, halted at some point. An event then has at most the sum of its probabilities in the runs
halted at each point.
About: source, in a model of the latch. Model: any hash. -/
theorem fault (s : SuiteId) {O : Bytes → Block} [Hashing O] : let S := s.row.rust
    (Api.Tolerates S (Api.sizesN S) ∧ Sum.Joined S) ∧
    (Sum.Sums ∧ Sum.Examples) ∧ Fault.OneNumber ∧ Fault.Replayed ∧ Fault.Price :=
  have t : Api.Tolerates s.row.rust (Api.sizesN s.row.rust) := Api.tolerates s.api s.api_noPanic
  ⟨⟨t, Sum.joined sums.1.1 t⟩, sums, latch⟩

end Sylvanite.Claim
