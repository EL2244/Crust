import Aggregate.Built.Statement
import Aggregate.RingForm.Statement.Digest
import Aggregate.RingForm.Statement.Outer
import Aggregate.Statement.LazyShown
open Aggregate.Iop.Entries Aggregate.Lazy

/-!
# Two-layer Moraine with the ring digest: the scheme and its bounds

Registration commits to a key list with the pairs of polynomials of its keys under a salt. The verifier gets the list's
header, the messages and the aggregate. Each inner proof covers some indices of the list, and its digest stands in the
witness of the outer circuit, in the words of sixteen spare slots. This file writes the scheme of the version byte 0x77
as a Form, and states its bounds. The hash to pairs is a uniform table of 2^64 streams. The scheme's saltings are
`onRequest` and `shown`.

The game is larger than the scheme in three ways, each of which only helps the adversary. A hashed salt reads keys alone,
so only a drawn registration binds weights, and the verifier's threshold enters in `Weighted` alone. The tests on lengths
and on the header stay in the check. Messages are any strings of up to 207 bytes. That honest aggregates pass is not
proved.

The bounds end at three assumptions. Ring-LWE is the digest's own instance: degree 4,096, modulus 8380417 * 8257537, a
secret from CBD_1, errors from CBD_6 and one sample for each of 2^64 addresses, or for each read on demand. EUF-CMA is
that of ML-DSA-65 with internal signing on all strings. The inner game on the fixed inner hash has no reduction. That hash
is the sponge on Keccak-p[1600, 12] of the module form, and registration is trusted as there. Here the
root of a list, the hash of messages, the places of the digest words, the absent key, and the keys and matrices of the
outer systems are free. At other values than the circuit's the inner game may be easy, and a costly root voids the other
terms too, since the reductions run it. `Joined` fixes all but the keys.

Each reduction runs the list decoder once, which costs under 2^95 gates with Koetter's routine and is not counted with
another. Outside `OnDemand` each reduction draws all 2^64 streams. The calls of honest provers, under 2^29 for a proof on
average, count among those of the adversary. The bound `b` limits the loops of honest parties, signing is hedged, and the
verifier's loops have no bound. The printed figures price extraction alone, and all other terms stand once for each honest
key. At `shown` the reductions draw the whole salt function, so the bounds have content at `onRequest`, and for quantum
calls of the salt hash through `Readers`. `Weighted` has one threshold, for what is counted and for what is willing.
-/

noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Form Aggregate.Iop.KeyLists.Form Digest.Family
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Entry Call gives classOf)
open Common (Bytes)
open Fips204 (real Bound expandA ml65 pkDecode)
open Aggregate.Built (Salting onRequest)

/-! ## Keys, lists and submissions -/

/-- The streams that give pairs of polynomials, the digest on them, and a table of streams by address. -/
def source : Streams.Source (KeyMatrix (ring 4096)) := Streams.pairs 4096
@[inherit_doc source] abbrev digest : DigestScheme Addr := Streams.digest source Addr
@[inherit_doc source] abbrev Table : Type := Addr → source.X
/-- The values of a pair as registration reads them: the upper polynomial, then the lower. -/
def values (G : KeyMatrix (ring 4096)) : Vals := fun r =>
  .ofNat _ (G (if r.val < 4096 then .inl 0 else .inr 0) 0 (.ofNat _ r.val)).val
/-- The keys of a list of keys with weights, key `j`, and the values of the keys' pairs. -/
def keys (l : Lst) : List _root_.Common.Bytes := l.map Prod.fst
@[inherit_doc keys] def key (l : Lst) (j : ℕ) : _root_.Common.Bytes := (keys l).getD j []
@[inherit_doc keys]
def pairs (T : Table) (l : Lst) : List Vals := (keys l).map fun pk => values (Streams.matrices source T (addr pk))
/-- Registration takes the list: it passes the tests on length, weights and addresses, each address has a pair, and
ExpandA ends on each key. -/
def Taken (T : Table) (l : Lst) : Prop := ¬ Refuses l ∧ ∀ pk ∈ keys l,
  (source.read (T (addr pk))).isSome ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome

/-- The count of inner proofs that a system's byte names. -/
def kOf (b : Cls) : ℕ :=
  ((([(17, 8, 8, 1), (19, 8, 8, 1), (21, 8, 8, 4), (23, 8, 8, 4), (113, 10, 10, 1), (115, 10, 10, 1), (117, 10, 10, 4),
    (119, 10, 10, 4), (25, 14, 12, 1), (27, 14, 12, 1), (121, 14, 12, 4), (123, 14, 12, 4)] : List (ℕ × ℕ × ℕ × ℕ)).lookup
      b.val).map fun x => x.2.2).getD 0

/-- A key list with weights and its salt, which name the identifier that the verifier holds. Then what the verifier is
handed: a header, the messages and the aggregate's bytes. -/
structure Sub where
  list : Lst
  salt : KeyLists.Salt
  shown : Words Nw
  call : Entries.Call
  bytes : _root_.Common.Bytes

variable (F : Fixed Nw)

namespace Sub
variable (o : Sub)
/-- The statement of the outer proof. -/
def claim (T : Table) : Outer.Claim := ⟨build F 0x77 o.list (RingForm.pairs T o.list) o.salt, o.shown, o.call, o.bytes⟩
/-- The system that the first byte names, the class of the list's size, and the entry of inner proof `c`: a shard of the
list and a bitmap. -/
def cls : Cls := o.bytes.headD 0
@[inherit_doc cls] def shape : Shape := classOf (listSize o.shown)
@[inherit_doc cls]
def entry (c : ℕ) : Entry := entryOf ((o.bytes.drop (1 + c * entryLen (listSize o.shown))).take (entryLen (listSize o.shown)))
/-- The indices that inner proof `c` covers, their messages in rising order, and the message of index `j`. -/
def indices (c : ℕ) : Finset ℕ := (o.entry c).indices o.shape
@[inherit_doc indices] def roll (c : ℕ) : List _root_.Common.Bytes := o.call.msgList o.shape (o.entry c)
@[inherit_doc indices] def message (c j : ℕ) : _root_.Common.Bytes := gives (o.roll c) (o.entry c).bm (o.shape.offset j)
/-- The pairs of an index and a message that an accepting check returns. -/
def pairs : List (ℕ × _root_.Common.Bytes) := pairList o.shape (kOf o.cls) o.entry o.call
/-- The first inner proof that covers the index of key `e.1` with the message `e.2`. -/
def leaf (e : _root_.Common.Bytes × _root_.Common.Bytes) : ℕ :=
  let j := (keys o.list).idxOf e.1
  sInf {c | c < kOf o.cls ∧ j ∈ o.indices c ∧ o.message c j = e.2}
end Sub

/-- The words of spare slot `k` that inner proof `c` shows, read from the values `w` of the circuit's words, and zero at
all other places. -/
def shownWords (b : Cls) (w : ℕ → Fields.K) (c k x : ℕ) : BitVec 64 :=
  (Fidelity.Top.clearAt k x).elim 0 fun _ => clearOf F b w c k x

/-- The scheme. A salt that does not fit leaves a statement with no bytes, which the verifier refuses. The digest of the
inner proof that covers a pair is read from the witness's words of its spare slots. -/
def form (b : Bound) (S : Salting) : Form (mldsa65 real b) digest where
  Stmt := Outer.Claim
  Sub := Sub
  List' := S.List'
  Salt := S.Value
  finite := S.finite
  inhabited := S.inhabited
  proof := Outer.system F
  hashed := S.hashed
  admitted T lists o := S.registered lists o.list o.salt ∧ Taken T o.list
  stmt T s₀ o := if S.fits s₀ (keys o.list) o.salt then o.claim F T else { o.claim F T with bytes := [] }
  asserts o := o.pairs.map fun p => (key o.list p.1, p.2)
  place _ e := addr e.1
  cover o e := (o.indices (o.leaf e)).image fun j => addr (key o.list j)
  digest o w e := Ring.read (limit := 4096) (shownWords F o.cls w (o.leaf e))
  unpack pk M Y := signatureOf real pk M (spread (limit := 4096) Y)

/-! ## The bounds -/

/-- The fixed parts at which the outer proof's rows are the relation of its matrices, and its extractor is the list
decoder. -/
abbrev closed (F₀ : Fixed Nw) (sol : Solver) : Fixed Nw := pinned F₀ (each F₀) sol

/-- **The digest decodes,** but for 2^-2800 over the trapdoor and the errors of the table, for each set of at most 4,096 signers. -/
def Decodes : Prop := digest.Binds (Streams.narrow source) ∧ digest.wide (Streams.narrow source) ≤ 1 / 2 ^ 2800

/-- **The bound for classical adversaries** against `U` honest keys that call the outer hash `n` times: the extraction
error and, for each key, one advantage against ring-LWE, one against EUF-CMA of ML-DSA-65 and one in the inner game. The
extraction error is about 2^-78 at n = 2^64 and about 1/2 at n = 2^128. -/
def Headline : Prop :=
  ∀ F₀ sol, sol.Ok → ∀ b S U n (A : (form (closed F₀ sol) b S).Adversary U), Hashes A n →
    let aim (u : Fin U) (pk : Fin U → _root_.Common.Bytes) := addr (pk u)
    advantage A.machine ≤ Aggregate.Outer.error n +
      ∑ u, (Streams.lweOf source (Form.tester A.machine (aim u) (· = u) (Outer.Relation (closed F₀ sol))) +
        (mldsa65 real b).euf .closed (Form.forger A.machine (aim u) (· = u) u) + Form.inner (Form.player A.machine (aim u) (· = u)))

/-- **The same for quantum adversaries,** with `q` calls of the outer hash in superposition in `d` layers and `n`
classical calls. The reductions run the adversary beside a compressed oracle, and ring-LWE is read with quantum random
access to its samples. `Readers` names them as quantum programs. The compressed oracle costs about (3 d + n) (3 q + 5 n) comparisons, and reads
of the table are not counted. At `onRequest` the salt hash is called classically, and `shown` serves reads in
superposition. The extraction error is about 2^-45 at q = 2^64 and d = 2^32 with at most 2^80 classical calls (2^-42 with
2^96), and at least 2^-13 at q = d = 2^64. Both errors fall short of the level of ML-DSA-65. The figures price the
first term alone, and the three assumptions are read at the size of the reductions. -/
def HeadlineQuantum : Prop :=
  ∀ F₀ sol, sol.Ok → ∀ b S U W [Fintype W] K, let G := form (closed F₀ sol) b S
    ∀ [Fintype G.proof.In] [AddCommGroup G.proof.Out] (A : Quantum.Adversary G U W K) q d n (a e : ℝ), 0 < a → 0 < e →
    A.Meets q d n →
    let M := A.machine ((Outer.core (closed F₀ sol)).keyed cv).extract
    let aim (u : Fin U) (pk : Fin U → _root_.Common.Bytes) := addr (pk u)
    advantage A.shadow.machine ≤ Aggregate.Outer.quantumError a e q d n +
      ∑ u, (Streams.lweOf source (Form.tester M (aim u) (· = u) (Outer.Relation (closed F₀ sol))) +
        (mldsa65 real b).euf .closed (Form.forger M (aim u) (· = u) u) + Form.inner (Form.player M (aim u) (· = u)))

/-- The addresses of the listed keys, and that of the empty key, which stands for an index outside the list. -/
def named (o : Sub) : List Addr := addr [] :: (keys o.list).map addr
open Aggregate.Lazy in
/-- **The classical bound with reductions that make only the entries that are read.** With `t` reads and lists of at most
`L - 1` keys, the reduction to ring-LWE asks for at most `t + L` samples. The set-up's value is drawn whole, which at
`shown` is the whole salt function, so there the bound has no content on demand. -/
def OnDemand : Prop := ∀ F₀ sol, sol.Ok → ∀ b S U n (B : Reader (form (closed F₀ sol) b S) U), Hashes B.whole n →
  let aim (u : Fin U) (pk : Fin U → _root_.Common.Bytes) := addr (pk u)
  let P := Streams.pointwise source Addr
  let solver (u : Fin U) :=
    Lazy.mix (ring 4096) 0 (Streams.written source (Aggregate.Lazy.tester P named B (aim u) (· = u) (Outer.Relation (closed F₀ sol))))
  (advantage B.whole.machine ≤ Aggregate.Outer.error n + ∑ u, (Lazy.lwe _ (solver u) +
    (mldsa65 real b).euf .closed (Aggregate.Lazy.forger P named B (aim u) (· = u) u) + Form.inner (Aggregate.Lazy.player named B (aim u) (· = u)))) ∧
  ∀ t L u, B.Reads named t L → (solver u).Calls (fun _ => true) (t + L)
open Aggregate.Lazy in
/-- **Salts on request.** The other counts of `OnDemand` at `onRequest`, where the set-up's value is one salt of 56 bytes.
Let the adversary read `t` streams, register `c` lists and submit a list of at most 16,320 keys. Each forger and player
takes at most `t + 16321` streams, and each run takes at most `c` salts beside that of the set-up. -/
def OnRequest : Prop := ∀ F b U t c (B : Reader (form F b onRequest) U),
  let aim (u : Fin U) (pk : Fin U → _root_.Common.Bytes) := addr (pk u)
  (B.Reads named t 16321 → ∀ u,
    (∀ pk k, (forging (Streams.pointwise source Addr) named B (aim u) (· = u) u pk k).Calls (·.isRight) (t + 16321)) ∧
    ∀ keys s, (playing named B (aim u) (· = u) keys s).Calls (·.isRight) (t + 16321)) ∧
  (B.Registers c → B.Salts named c ∧ ∀ u keys s, (playing named B (aim u) (· = u) keys s).Calls (·.isLeft) c) ∧
  Nat.card (form F b onRequest).Salt = 256 ^ 56

/-- The threshold reading. The members and their weights are those of the list that names the identifier. The check adds
the weights of the indices that it returns, each once, as it reads them from the commitment that it is shown. -/
def tally (b S) (threshold : Sub → ℕ) (message : Sub → _root_.Common.Bytes) : Silent.Tally (form F b S) where
  members o := (keys o.list).toFinset
  weight o (k : _root_.Common.Bytes) := (o.list.getD ((keys o.list).idxOf k) ([], 0)).2
  counted o := ∑ j ∈ (o.pairs.map Prod.fst).toFinset, weightOf o.shown j
  threshold := threshold
  message := message
/-- **Weights are bound.** A total that meets the threshold, with too little willing or corrupt weight in the list, costs
the extraction term and a forgery of the aggregate. -/
def Weighted : Prop := ∀ F b S t m U (M : (form F b S).Machine U),
  (tally F b S t m).forged M ≤ unextracted M + advantage M

end Aggregate.RingForm
