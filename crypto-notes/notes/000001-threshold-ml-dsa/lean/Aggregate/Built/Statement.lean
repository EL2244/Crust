import Aggregate.Built.Statement.Keys
import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Outer.Statement.Built
import Aggregate.Statement.Inner
import Aggregate.Statement.Threshold
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Built Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.Oracle Aggregate.Reader.Mod

/-!
# The built two-layer Moraine in the games of Aggregate.Statement

Registration commits to a key list with its matrices under a salt. The verifier gets the list's commitment, the
messages and the aggregate. Each inner proof covers some indices of the list, and its digest stands in the witness of
the outer circuit. This file writes the scheme as a Form, states its bound, and states what a win of its inner game shows.

The game is larger than the scheme in three ways, each of which only helps the adversary. A hashed salt reads keys alone,
so only a drawn registration binds weights, and the verifier's threshold enters in `Weighted` alone. The relation holds the tests on indices, messages and claims,
while the tests on lengths and on the header stay in the check. Messages are any strings of up to 207 bytes, so
unforgeability is that of internal signing on all strings. A witness gives an accepted proof (`Outer.Complete`), and one
sample has a witness by a run of the kernel (`Honest.Kernel.Shown`, run/aggregate-sample.sh, with the record run/aggregate-sample.last). That valid signatures give a witness is not proved.

The bound ends at three assumptions. Module-LWE is the digest's own instance: rank 16, modulus 8380417 * 8257537, a secret
from CBD_1, errors from CBD_6 and 2 * 2^64 samples. EUF-CMA is that of ML-DSA-65. The inner game on the fixed inner hash
has no reduction: `Below` and `Events` say what a win shows, and `IdealHash` prices those events for a uniform function
alone. That hash is a sponge on Keccak-p[1600, 12], the last 12 rounds of the permutation of SHAKE, with a capacity of 512
bits, digests of 448 bits and a salt of 443 bits. Registration is trusted: it computes the identifier from the true table,
and a drawn salt must be uniform and unknown until the list is fixed, which nobody can test. One call of the outer hash stands for all SHA-512 blocks of a round, and the hash to matrices is a uniform table of
2^64 streams. Each reduction runs the list decoder once. At the solver `Outer.koetter` it is the routine of
`Decode.Written`, with under 2^95 gates and fewer than 4,096 tests of the relation. The statements on the circuit take `Premises`, whose three tests
run/aggregate-kernel.sh has the kernel check on the files of the build, in modules that it generates. The record of a pass is run/aggregate-kernel.last.
-/

noncomputable section
namespace Aggregate.Built
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form
open Aggregate.Iop.Entries (Entry Call gives)
open Aggregate.Iop.KeyLists (Lst Addr Salt SName sName addr bitsOfK Solver)
open Aggregate.Iop.Mod.Indices (classOf)
open Common (Bytes)
open Fips204 (real Bound expandA ml65 pkDecode)

/-! ## Key lists and submissions -/

/-- The keys of a list of keys with weights, key `j`, and the matrices of the keys in the table. -/
def keys (l : Lst) : List Bytes := l.map Prod.fst
@[inherit_doc keys] def key (l : Lst) (j : ℕ) : Bytes := (keys l).getD j []
@[inherit_doc keys] def mats (T : Addr → Digest.Stream) (l : Lst) : List (Mod.Mat Mod.pinned) :=
  (keys l).map fun pk => residues (matrices T (addr pk))
/-- Registration takes the list: it passes the tests on length, weights and addresses, each address has a matrix, and
ExpandA ends on each key. -/
def Taken (T : Addr → Digest.Stream) (l : Lst) : Prop := ¬ Mod.Scheme.Refuses l ∧ ∀ pk ∈ keys l,
  (Digest.matrixOf (T (addr pk))).isSome ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome

/-- A key list with weights and its salt, which name the identifier that the verifier holds. Then what the verifier is
handed: a commitment, the messages and the aggregate's bytes. -/
structure Sub where
  list : Lst
  salt : KeyLists.Salt
  shown : CompileOuter.Words Nw
  call : Entries.Call
  bytes : Bytes

variable (F : Mod.Scheme.Fixed Nw)

namespace Sub
variable (o : Sub)
/-- The statement of the outer proof. -/
def claim (T : Addr → Digest.Stream) : Outer.Claim := ⟨Mod.Scheme.build F o.list (mats T o.list) o.salt, o.shown, o.call, o.bytes⟩
/-- The system that the first byte names, and the entry of inner proof `c`: a shard of the list and a bitmap. -/
def cls : Cls := o.bytes.headD 0
@[inherit_doc cls]
def entry (c : ℕ) : Entries.Entry :=
  entryOf ((o.bytes.drop (1 + c * Mod.entryLen (listSize o.shown))).take (Mod.entryLen (listSize o.shown)))
/-- The indices that inner proof `c` covers, their messages in rising order, and the message of index `j`. -/
def indices (c : ℕ) : Finset ℕ := (shape o.cls).named (o.entry c)
@[inherit_doc indices] def messages (c : ℕ) : List Bytes := (shape o.cls).msgList o.call (o.entry c)
@[inherit_doc indices] def message (c j : ℕ) : Bytes := gives (o.messages c) (o.entry c).bm ((shape o.cls).offset j)
/-- The pairs of an index and a message that an accepting check returns. -/
def pairs : List (ℕ × Bytes) :=
  match o.call with
  | .each pairLists => pairLists.flatten
  | .one M => (((range (innerCount o.cls)).biUnion o.indices).sort (· ≤ ·)).map (·, M)
/-- The first inner proof that covers the index of key `e.1` with the message `e.2`. -/
def inner (e : Bytes × Bytes) : ℕ :=
  let j := (keys o.list).idxOf e.1
  sInf {c | c < innerCount o.cls ∧ j ∈ o.indices c ∧ o.message c j = e.2}
/-- The key at the address `β`, with its message in that inner proof. -/
def signer (e : Bytes × Bytes) (β : Addr) : Bytes × Bytes :=
  let j := ((keys o.list).map addr).idxOf β
  (key o.list j, o.message (o.inner e) j)
end Sub

/-! ## The scheme -/

/-- How a list gets its salt. `registered` reads the record of registrations, and `fits` the value of the set-up. -/
structure Salting where
  (List' Value : Type) [finite : Fintype Value] [inhabited : Nonempty Value]
  hashed : List' → Prop
  registered : List (List' × Value) → Lst → KeyLists.Salt → Prop
  fits : Value → List Bytes → KeyLists.Salt → Prop
/-- Registration draws the salt for a list of keys with weights, or a random oracle gives it on the string of the keys' hashes. The
adversary chooses at each call. -/
def onRequest : Salting :=
  { List' := Lst ⊕ SName, Value := KeyLists.Salt, hashed l := l.isRight
    registered lists l σ := (.inl l, σ) ∈ lists ∨ (.inr (sName (keys l)), σ) ∈ lists, fits _ _ _ := True }
/-- The whole salt function is drawn after the table and shown to all. This serves adversaries that call the salt hash in
superposition. Testers and forgers draw it whole too, so classical bounds on demand have content at `onRequest`. -/
def shown : Salting :=
  { List' := Empty, Value := SName → KeyLists.Salt, hashed _ := False, registered _ _ _ := True
    fits salts l σ := σ = salts (sName l) }

/-- The scheme. A salt that does not fit leaves a statement with no bytes, which the verifier refuses. -/
def form (b : Bound) (S : Salting) : Form (mldsa65 real b) (moduleDigest Addr) where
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
  cover o e := (o.indices (o.inner e)).image fun j => addr (key o.list j)
  digest o w e := Digest.ofWords fun i => bitsOfK (w (F.clear o.cls (o.inner e) i))
  unpack := signatureOf real

/-- **The bound for the built scheme.** Let the rows be the relation of the outer systems' own matrices and the
extractor the list decoder. Matrices, the commitment, the hash of messages and the places of digest words are free here,
and `Joined` fixes them. The keys of the systems stay free. A classical adversary against `U` honest keys that calls the outer hash `n` times wins with
at most the extraction error and, for each key, two advantages against Module-LWE, one against EUF-CMA of ML-DSA-65 and
one in the inner game. The extraction error is 2^-78 at n = 2^64 and about 1/2 at n = 2^128.
These figures price the first term alone, and the other three are paid for each of the `U` keys. -/
def Headline : Prop :=
  ∀ F₀ sol, SolverOk sol → ∀ b S U n (A : (form (closedForm F₀ sol) b S).Adversary U), Form.Hashes A n →
    let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    advantage A.machine ≤ (n + 1692) / 2 ^ 142 + (n + 1692) ^ 2 / 2 ^ 257 +
      ∑ u, (mlwe (tester A.machine (aim u) (· = u) (Outer.Relation (closedForm F₀ sol))) +
        (mldsa65 real b).euf .closed (forger A.machine (aim u) (· = u) u) + Form.inner (player A.machine (aim u) (· = u)))

/-- **The same for quantum adversaries,** with `q` calls of the outer hash in superposition in `d` layers and `n` classical
calls. The reductions run the adversary beside a compressed oracle, and `Readers` names them as quantum programs. With the salting `shown`, the adversary may read the
salt hash in superposition too. The extraction error is about 2^-45 at q = 2^64 and d = 2^32 with at most 2^80 classical calls, and at least 2^-13 at q = d = 2^64.
Both errors fall short of the level of ML-DSA-65. The figures price the first term alone: a reduction beside the compressed
oracle takes about (3 d + n) (3 q + 5 n) comparisons, and the three assumptions are read at that size. -/
def HeadlineQuantum : Prop :=
  ∀ F₀ sol, SolverOk sol → ∀ b S U W [Fintype W] K, let F := form (closedForm F₀ sol) b S
    ∀ [Fintype F.proof.In] [AddCommGroup F.proof.Out] (A : Quantum.Adversary F U W K) q d n (a e : ℝ), 0 < a → 0 < e →
    A.Meets q d n →
    let M := A.machine ((Outer.core (closedForm F₀ sol)).keyed Reader.cv).extract
    let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    advantage A.shadow.machine ≤ Outer.quantumError a e q d n +
      ∑ u, (mlwe (tester M (aim u) (· = u) (Outer.Relation (closedForm F₀ sol))) +
        (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u) + Form.inner (player M (aim u) (· = u)))

/-- The threshold reading. The members and their weights are those of the list that names the identifier. The check adds
the weights of the indices that it returns, each once, as it reads them from the commitment that it is shown. -/
def tally (b S) (threshold : Sub → ℕ) (message : Sub → Bytes) : Silent.Tally (form F b S) where
  members o := (keys o.list).toFinset
  weight o (k : Bytes) := (o.list.getD ((keys o.list).idxOf k) ([], 0)).2
  counted o := ∑ j ∈ (o.pairs.map Prod.fst).toFinset, weightOf o.shown j
  threshold := threshold
  message := message
/-- **Weights are bound.** A total that meets the threshold, with too little willing or corrupt weight in the list, costs
the extraction term and a forgery of the aggregate. -/
def Weighted : Prop := ∀ F b S t m U (M : (form F b S).Machine U),
  (tally F b S t m).forged M ≤ unextracted M + advantage M

/-! ## The layer below

Here the matrices of the outer systems come from the pinned lists `file` with the placements `P`, and commitments and
hashes of messages come from the hash that the circuit evaluates. This instance is one of those of `Headline`. -/

open Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.Mod.InnerGame Aggregate.Iop.Oracle
open Aggregate.Iop.Fidelity (limbs embAlg)
open Aggregate.Iop.Fidelity.Shown (sorts System input cut texts foldReader wide fill)
open Aggregate.Iop.Fidelity.Built (asked value)
open Aggregate.Iop.Fields (E4)

variable (F₀ : Mod.Scheme.Fixed Nw) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert) (sol : Solver)

/-- The twelve systems, the game of their inner proofs, and that game with the fold of claims. -/
abbrev pinnedSystems := systems (End.names F₀) file
@[inherit_doc pinnedSystems] abbrev proofs := game (pinnedSystems F₀ file) doms
@[inherit_doc pinnedSystems] abbrev withFold := foldGame (foldReader (pinnedSystems F₀ file)) (proofs F₀ file)
/-- An input of the inner hash, with its salt and label. -/
abbrev Input := Oracle.Cell sorts
/-- The calls of registration on a list, then the calls `more`, cut at 2^25. -/
def calls (T : Addr → Digest.Stream) (l : Lst) (σ : KeyLists.Salt) (more : List Input) : List Input :=
  (End.regCells limbs (fixed F₀ file P sol) (keys l) (mats T l) σ ++ more).take (2 ^ 25)

/-- An inner proof: the list and its salt, an entry with its messages, the transcript, and the verifier's calls. -/
structure InnerProof where
  list : Lst
  salt : KeyLists.Salt
  entry : Entries.Entry
  messages : List Bytes
  chain : Oracle.Chain sorts
  calls : List Input

/-- The transcript is one of a pinned system of the list's class, under the list's salt and on the registered commitment
of the entry's shard, and its rounds have the calls of that class. It names the entry's bitmap and the digest. The native verifier accepts it, with its deferred
claims true. -/
def Runs (T : Addr → Digest.Stream) (π : InnerProof) (digest : Digest.Value) : Prop :=
  let reg := End.regCall limbs (fixed F₀ file P sol) (keys π.list) (mats T π.list) π.salt
  let st := π.chain.start
  ∃ b ∈ bytes, ∃ y ∈ system (End.names F₀) file b, y.pinned.ln = (classOf π.list.length).ln ∧ y.kind.Admits st ∧
    Cut y.kind π.chain ∧ st.salt = reg.salt ∧ reg.com π.entry.t = some (input (y.kind.pre.map Fields.word ++
      Shown.cut (y.kind.words 0 st.msg) y.kind.cls.before.length y.kind.coms)) ∧
    (headAt y.kind st).bm = π.entry.bm ∧ digest = Digest.ofWords (fun i => (headAt y.kind st).words i) ∧
    ∃ opened, (withFold F₀ file).Accepted (asked limbs (calls F₀ file P sol T π.list π.salt π.calls))
      ⟨π.chain, [texts π.messages], reg.word π.entry.t, opened⟩

/-- A claim on the value of a table at a point. -/
abbrev Evaluation := Σ n : ℕ, ((Fin n → E4) → E4) × (Fin n → E4) × E4
/-- A run of the fold: its calls, its transcript and the messages of each inner proof. -/
structure FoldRun where
  calls : List Input
  chain : Oracle.Chain sorts
  messages : List (List sorts.Txt)
/-- The claims that enter the fold `f`, on the table of the system's matrices and the messages. -/
def entering (f : FoldGame.Fold sorts E4) (msgLists : List (List sorts.Txt)) : List Evaluation :=
  List.ofFn fun j => ⟨_, foldTable f (FoldGame.named (foldReader (pinnedSystems F₀ file)) msgLists), f.P j, f.v j⟩
/-- The native verifier of the fold runs to its end, and leaves the claim `c`. -/
def Folds (cs : List Evaluation) (π : FoldRun) (c : Evaluation) : Prop :=
  let R := foldReader (pinnedSystems F₀ file)
  let D := asked limbs π.calls
  ¬ (proofs F₀ file).inner π.chain.start ∧ (withFold F₀ file).Tied D ⟨π.chain, π.messages, default, fun _ => none⟩ ∧
    ∃ u ∈ D π.chain.last, ∃ f, R.Admits π.chain.start f ∧ cs = entering F₀ file f π.messages ∧
      let s := FoldGame.state R f π.chain (π.chain.vals D) (R.draw u)
      s.todo = [] ∧ ∃ v, v * ClaimFold.weight f.S s.γ f.P s.Q = s.claim ∧
        c = ⟨_, foldTable f (FoldGame.named R π.messages), s.Q, v⟩

/-- An empty transcript. -/
def idle : Oracle.Chain sorts := .first ⟨0, 0, ⟨[], by simp⟩⟩
/-- The runs of the path, of the fold and of inner proof `c` that the values `w` of the circuit's words give. -/
def native (T : Addr → Digest.Stream) (o : Sub) (w : ℕ → Fields.K) (c : ℕ) : Option (Play Pinned.Rest) :=
  let F := fixed F₀ file P sol
  let x := o.claim F T
  (system (End.names F₀) file o.cls.val).map fun y => End.play F (keys o.list) (mats T o.list) o.salt x.com (x.bundle w) c
    ⟨none, 0, 0⟩ y (Tie.placement (P o.cls.val) y.whole.2) idle
/-- The calls of registration and of those runs, at the inner proof that covers the pair `e`. -/
def challenge (T : Addr → Digest.Stream) (o : Sub) (w : ℕ → Fields.K) (e : Bytes × Bytes) : List Input :=
  calls F₀ file P sol T o.list o.salt ((native F₀ file P sol T o w (o.inner e)).elim [] fun p => End.playCells p.toPlay)
/-- The label of an input with its digest, or with its next chaining value. On all inputs this function has trivial
collisions, such as a round with no call. `RealTarget` says what a collision among the challenger's calls shows. -/
def hash (c : Input) := ((proofs F₀ file).system.label c, (proofs F₀ file).system.key c (Built.value limbs c))

/-- What the values `w` give at the pair `e`: the inner proof, which reads no table, the first collision among the calls,
and the run of the fold with the claims that enter it and the claim that the statement holds. -/
def innerProof (o : Sub) (w : ℕ → Fields.K) (e : Bytes × Bytes) : InnerProof :=
  let r := native F₀ file P sol 0 o w (o.inner e)
  ⟨o.list, o.salt, o.entry (o.inner e), o.messages (o.inner e), r.elim idle (·.inner), r.elim [] fun p => End.playCells p.toPlay⟩
@[inherit_doc innerProof]
def firstClash (A : List Input) : Input × Input :=
  ((A ×ˢ A).find? fun x => x.1 ≠ x.2 ∧ hash F₀ file x.1 = hash F₀ file x.2).getD (idle.last, idle.last)
@[inherit_doc innerProof]
def foldRun (T : Addr → Digest.Stream) (o : Sub) (w : ℕ → Fields.K) (e : Bytes × Bytes) :
    List Evaluation × FoldRun × Evaluation :=
  let R := foldReader (pinnedSystems F₀ file)
  ((native F₀ file P sol T o w (o.inner e)).bind fun r => (R.fold r.fold.start).map fun f =>
    let msgLists := (List.range f.k).map r.msgList
    (entering F₀ file f msgLists, ⟨challenge F₀ file P sol T o w e, r.fold, msgLists⟩,
      ⟨_, foldTable f (FoldGame.named R msgLists), Fold.acc limbs embAlg r.σ _⟩)).getD ([], ⟨[], idle, []⟩, ⟨0, 0, 0, 0⟩)
/-- The list is taken, the entry lies in it, and the statement names the entry's addresses, keys and messages. -/
def Names (T : Addr → Digest.Stream) (π : InnerProof) (places : Finset Addr) (signer : Addr → Bytes × Bytes) : Prop :=
  let s := classOf π.list.length
  Taken T π.list ∧ s.Step4 π.list.length π.entry ∧ (∀ m ∈ π.messages, m.length ≤ 207) ∧
    places = (s.named π.entry).image (fun j => addr (key π.list j)) ∧
    ∀ j ∈ s.named π.entry, signer (addr (key π.list j)) = (key π.list j, gives π.messages π.entry.bm (s.offset j))

/-- The layer below the outer proof. -/
def layers (b : Bound) (S : Salting) : (form (fixed F₀ file P sol) b S).Layers where
  Pf := InnerProof
  In := Input
  Dig := _
  Claim := Evaluation
  Fold := FoldRun
  hash := hash F₀ file
  accepts p x π := S.registered p.2.2 π.list π.salt ∧ S.fits p.2.1 (keys π.list) π.salt ∧
    Names p.1 π x.places x.signer ∧ Runs F₀ file P sol p.1 π x.digest
  holds c := ClaimFold.Holds c.2.1 c.2.2
  folds := Folds F₀ file
  signer := Sub.signer
  proof y := innerProof F₀ file P sol y.sub y.wit y.pair
  clash p y := firstClash F₀ file (challenge F₀ file P sol p.1 y.sub y.wit y.pair)
  fold p y := foldRun F₀ file P sol p.1 y.sub y.wit y.pair

/-- The three tests on the lists and placements pass, the keys of the twelve systems differ, and registration runs
ExpandA. The program run/AggregateLists.lean runs the tests on the files of the build, with planted faults, and
run/aggregate-kernel.sh proves them in modules that it writes (see `Aggregate.Kernel`). Further rows in the lists would only narrow the relation, and could empty it. The test `Tie.exact`, which is run
beside these, shows that the files hold none. -/
def Premises : Prop := Passed file P ∧ Set.InjOn (End.names F₀) {b | b ∈ bytes} ∧ F₀.eA = expand

/-- **The outer circuit checks inner proofs faithfully.** -/
def Fidelity : Prop := ∀ F₀ file P sol b S, Premises F₀ file P → (layers F₀ file P sol b S).Faithful

/-- **So a winner of the inner game,** classical or quantum, has an accepted inner proof, a collision of the inner hash or a
false fold. Each case includes the game's own win, and in the first the inner statement is false. -/
def Below : Prop := ∀ F₀ file P sol b S Z, Premises F₀ file P → let L := layers F₀ file P sol b S
  Form.inner Z ≤ L.decided Z ∧ (L.cases Z).1 ≤ L.unsound (Z.map fun _ _ => L.below)

/-- **The bound at the built circuit,** with the inner game split into these three cases. They explain the assumption and
do not weaken it. The reductions draw the table whole, and `JoinedOnDemand` has the form with counted reads. -/
def Joined : Prop := ∀ F₀ file P sol b S U n (A : (form (fixed F₀ file P sol) b S).Adversary U), SolverOk sol →
  Premises F₀ file P → Form.Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ (n + 1692) / 2 ^ 142 + (n + 1692) ^ 2 / 2 ^ 257 +
    ∑ u, (mlwe (tester A.machine (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))) +
      (mldsa65 real b).euf .closed (forger A.machine (aim u) (· = u) u) +
      (layers F₀ file P sol b S).decided (player A.machine (aim u) (· = u)))
/-- **The same for quantum adversaries.** The reductions are classical runs beside the compressed oracle that draw the
table whole, and at `shown` the salt function, where the terms bound nothing. `Readers` names quantum programs, and `Below`
applies to their players. The three cases have no reduction. -/
def JoinedQuantum : Prop := ∀ F₀ file P sol b S U W [Fintype W] K, let F := fixed F₀ file P sol; let G := form F b S
  ∀ [Fintype G.proof.In] [AddCommGroup G.proof.Out] (A : Quantum.Adversary G U W K) q d n (a e : ℝ), 0 < a → 0 < e →
    SolverOk sol → Premises F₀ file P → A.Meets q d n →
    let M := A.machine ((Outer.core F).keyed Reader.cv).extract
    let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    advantage A.shadow.machine ≤ Outer.quantumError a e q d n + ∑ u, (mlwe (tester M (aim u) (· = u) (Outer.Relation F)) +
      (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u) +
      (layers F₀ file P sol b S).decided (player M (aim u) (· = u)))

/-- The first capacity of an input, and its blocks of 16 words, the last one first. -/
def opening : Input → List Fields.K
  | .hash s l w => (List.range 6).map (Shown.wide s) ++
      [l.1 + Fields.word (l.2 * 2 ^ 16 + (if l.2.val = 0x29 then 0 else w.1.length) * 2 ^ 40), Shown.wide s 6]
  | .start st => ivFs limbs (Shown.wide st.salt) st.tag
  | .step k _ => List.ofFn k
@[inherit_doc opening]
def blocks : Input → List (List Fields.K)
  | .hash _ l w => let m := if l.2.val = 0x29 then Fields.word w.1.length :: w.1 else w.1
      (List.range ((m.length - 1) / 16 + 1)).reverse.map fun i => Shown.fill ((m.drop (16 * i)).take 16)
  | .start st => st.msg.1
  | .step _ m => m.1
/-- The inputs of the permutation, each a block with a capacity, that the blocks give from the capacity `cap`. -/
def sponge (cap : List Fields.K) : List (List Fields.K) → List (List Fields.K × List Fields.K)
  | [] => []
  | ws :: older => (ws, enter limbs cap older) :: sponge cap older
/-- Two inputs of the permutation give the same seven digest lanes or the same eight capacity lanes, or one gives the
starting state of a hash or of a transcript. -/
def Target (A : List Input) : Prop :=
  let I := A.flatMap fun c => sponge (opening c) (blocks c)
  (∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ (bufOut limbs x.1 x.2 = bufOut limbs y.1 y.2 ∨
    capOut limbs x.1 x.2 = capOut limbs y.1 y.2)) ∨
  ∃ x ∈ I, ∃ c ∈ A, (∀ k m, c ≠ .step k m) ∧ capOut limbs x.1 x.2 = opening c
/-- The calls are inputs of hashes under the salt `s` with the tag 0 or 1, and the rounds of two transcripts under different
tags. Each round has a call, and takes the chaining value that the rounds before it give from the starting state of `s`. -/
def Rooted (s : sorts.Salt) (A : List Input) : Prop := ∃ t t' a b ra rb, Shown.Lists limbs s t a ra ∧
  Shown.Lists limbs s t' b rb ∧ t ≠ t' ∧ (∀ c ∈ a.prefixes ++ b.prefixes, (WalkGame.lastMsg c).1 ≠ [] ∧ c.last ∈ A) ∧
    ∀ c ∈ A, (∃ l w, c = .hash s l w ∧ l.1 ∈ [Fields.word 0, Fields.word 1]) ∨ ∃ p ∈ a.prefixes ++ b.prefixes, c = p.last
/-- **A collision among rooted calls is a real target.** A round with no call, a round from a capacity that no earlier
round gives, and a hash call under another salt are not rooted. -/
def Roots : Prop := (∀ s A, Rooted s A → (Shown.base doms).system.ST (asked limbs A) → Target A) ∧
  (∀ s A k m, .step k m ∈ A → (m.1 = [] ∨ ∀ c ∈ A, (∃ s l w, c = .hash s l w) ∨ (Built.value limbs c).1 ≠ k) → ¬ Rooted s A) ∧
  ∀ s s' A l w, .hash s' l w ∈ A → s' ≠ s → ¬ Rooted s A
/-- **The collision term names a real target** on the permutation. -/
def RealTarget : Prop := ∀ F₀ file P sol b S, Premises F₀ file P → let L := layers F₀ file P sol b S
  ∀ h y, Candidate.Passes y h → L.Collides (L.clash h.public y) →
    Target (challenge F₀ file P sol h.table y.sub y.wit y.pair)

/-- The bad event in a record of calls of the inner hash: a collision, an accepted inner proof with no good table
behind it, or an accepted fold with a false input. -/
abbrev Bad (D : Compressed.DB Input sorts.Val) : Prop := Miss (foldReader (pinnedSystems F₀ file)) (proofs F₀ file) D

/-- **Each of the three cases is the bad event,** among the calls that registration and the native runs make. -/
def Events : Prop := ∀ F₀ file P sol b S, Premises F₀ file P →
  let F := form (fixed F₀ file P sol) b S
  let L := layers F₀ file P sol b S
  ∀ (p : F.Public) (y : F.Candidate), let x := (L.below y).1
    (L.accepts p x (L.below y).2 ∧ ¬ ∃ X, (moduleDigest Addr).Opens p.1 x.places x.digest X ∧ ∀ β ∈ x.places,
      Valid _ (x.signer β).1 (x.signer β).2 (F.unpack (x.signer β).1 (x.signer β).2 (X β))) ∨
    L.Collides (L.clash p y) ∨ L.Misfolds (L.fold p y) →
    Bad F₀ file (asked limbs (challenge F₀ file P sol p.1 y.sub y.wit y.pair))

/-- **The challenger's calls are rooted** at the salt of a submission that passes. So `Events` speaks of rooted calls. No
theorem joins the event among them to `IdealHash`. -/
def Chained : Prop := ∀ F₀ file P sol b S, Premises F₀ file P → ∀ (h : (form (fixed F₀ file P sol) b S).Held) y,
  Candidate.Passes y h → Rooted (Built.saltOf y.sub.salt) (challenge F₀ file P sol h.table y.sub y.wit y.pair)

/-- **The bad event under an ideal hash.** Let the inner hash be a uniform function of whole inputs, and let a program
make `q` calls in superposition in `d` layers and `n` classical calls, the challenger's calls (up to 2^25) among them.
Of the premises this takes the test on the tables and that the keys differ. The circuit evaluates a fixed hash, which an
adversary computes with no counted call, so this bound is evidence for the assumption on the inner game and no theorem
joins it to `Headline`. On the built hash `Bad` holds after two free calls, such as a round and its second call from the middle capacity. So the
bound is evidence for rooted calls alone (`Chained`), and it does not model the permutation below the hash. -/
def IdealHash : Prop := ∀ F₀ file, (∀ b ∈ bytes, ∃ c ∈ Mod.pinnedClasses, stackTest (Stack.wants c.2) c.1.n b (file b)) →
  Set.InjOn (End.names F₀) {b | b ∈ bytes} →
  ∀ (Mem : Type) [Fintype Mem] [Fintype Input] [Fintype sorts.Val] k (A : Prog Input sorts.Val Mem k) ψ (q d n : ℕ),
    A.Caps q d n → mass ψ = 1 →
    (q = 0 → A.prob ψ (Bad F₀ file) ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
    ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ (Bad F₀ file) ≤ yBound InnerGame.nums q d n (n / 2 ^ 218) a e ^ 2

end Aggregate.Built
