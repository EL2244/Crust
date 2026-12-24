import Aggregate.RingForm.Statement
import Aggregate.RingForm.Statement.Pinned
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.Oracle Aggregate.Lazy

/-!
# The ring form: what a win of the inner game shows

Here the matrices of the twelve outer systems come from the pinned lists `file` with the placements `P`, and the root of
a key list and the digests of message lists come from the hash that the circuit evaluates. This file defines
registration, the inner proofs and the fold as native verifiers, and the runs that the values of the circuit's words
give. The claims take `Premises`: three tests on the lists and placements, and keys of the systems that differ. The script run/aggregate-kernel-ring.sh proves
the tests in the kernel on the files of the build, in modules that it generates. `Outside` and `IdealHash` take the test on tables and the keys alone. No
theorem
reduces the three events to a standard assumption. The keys of the systems and the absent key stay free, so no premise
ties a key to its list. A good table has a valid signature in each signer's slot and the digest of their digits in the
spare slots. A wide trapdoor is one at which the digest does not decode.
-/

noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Form Aggregate.Iop.KeyLists.Form Digest.Family
open Aggregate.Iop.Fidelity (limbs embAlg)
open Compressed (DB)
open Aggregate.Iop.Oracle (mass yBound)
open Aggregate.Iop.Fidelity.Shown (sorts System input cut texts foldReader game)
open Aggregate.Iop.Mod.Fidelity (Cut)
open Aggregate.Iop.Fidelity.PinsTie (doms)
open Aggregate.Iop.Fidelity.Built (asked value regCall regCells chained playCells)
open Aggregate.Iop.Fields (E4)
open Aggregate.Iop.Entries (Entry gives classOf)
open Common (Bytes)
open Fips204 (real Bound)
open Aggregate.Built (Salting)

variable (F₀ : Fixed Nw) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert) (sol : Solver)

/-- The instance: matrices from the lists, places of digest words from the placements, the root and the digests of
message lists from the circuit's own hash, and the rows and extractor of `closed`. -/
def fixed : Fixed Nw := closed (Pinned.atFiles file P (Built.built limbs F₀)) sol

/-- The twelve systems, the game of their inner proofs, and that game with the fold of claims. -/
abbrev systems' := Pinned.systems (Pinned.names F₀) file
@[inherit_doc systems'] abbrev proofs := game (systems' F₀ file) doms
@[inherit_doc systems'] abbrev withFold := FoldGame.foldGame (foldReader (systems' F₀ file)) (proofs F₀ file)
/-- An input of the inner hash, with its salt and label. -/
abbrev Input := Oracle.Cell sorts
/-- The calls of registration on a list, then the calls `more`, cut at 2^25. -/
def calls (T : Table) (l : Lst) (σ : KeyLists.Salt) (more : List Input) : List Input :=
  (regCells limbs F₀ (keys l) (pairs T l) σ ++ more).take (2 ^ 25)

/-- An inner proof: the list and its salt, an entry with its messages, the transcript, and the verifier's calls. -/
structure InnerProof where
  list : Lst
  salt : KeyLists.Salt
  entry : Entries.Entry
  roll : List Bytes
  chain : Oracle.Chain sorts
  calls : List Input

/-- The transcript is one of a pinned system of the list's class, under the list's salt and on the registered commitment
of the entry's shard, and its rounds have the calls of that class. It names the entry's bitmap and the digest. The native
verifier accepts it, with its deferred claims true. It is the verifier as the circuit runs it: the count of used slots is
a word that a round tests, where the specified check computes it, and the opened rows are any that the calls hold. -/
def Runs (T : Table) (π : InnerProof) (digest : Value (ring 4096)) : Prop :=
  let reg := regCall limbs F₀ (keys π.list) (pairs T π.list) π.salt
  let st := π.chain.start
  ∃ b ∈ Rec.bytes, ∃ y ∈ Pinned.system (Pinned.names F₀) file b, y.pinned.ln = (classOf π.list.length).ln ∧
    y.kind.Admits st ∧ Cut y.kind π.chain ∧ st.salt = reg.salt ∧ reg.com π.entry.t = some (input
      (y.kind.pre.map word ++ Shown.cut (y.kind.words 0 st.msg) y.kind.cls.before.length y.kind.coms)) ∧
    (y.kind.head st).M.bm = π.entry.bm ∧ digest = Ring.read (y.kind.head st).clear ∧
    ∃ opened, (withFold F₀ file).Accepted (asked limbs (calls F₀ T π.list π.salt π.calls))
      ⟨π.chain, [texts π.roll], reg.word π.entry.t, opened⟩

/-- A claim on the value of a table at a point. -/
abbrev Evaluation := Σ n : ℕ, ((Fin n → E4) → E4) × (Fin n → E4) × E4
/-- A run of the fold: its calls, its transcript and the messages of each inner proof. -/
structure FoldRun where
  calls : List Input
  chain : Oracle.Chain sorts
  rolls : List (List sorts.Txt)
/-- The claims that enter the fold `f`, on the table of the system's matrices and the messages. -/
def entering (f : FoldGame.Fold sorts E4) (msgLists : List (List sorts.Txt)) : List Evaluation :=
  List.ofFn fun j => ⟨_, f.g (FoldGame.named (foldReader (systems' F₀ file)) msgLists), f.P j, f.v j⟩
/-- The native verifier of the fold runs to its end, and leaves the claim `c`. Its salt and the lengths of its rounds
are free. -/
def Folds (cs : List Evaluation) (π : FoldRun) (c : Evaluation) : Prop :=
  let R := foldReader (systems' F₀ file)
  let D := asked limbs π.calls
  ¬ (proofs F₀ file).inner π.chain.start ∧ (withFold F₀ file).Tied D ⟨π.chain, π.rolls, default, fun _ => none⟩ ∧
    ∃ u ∈ D π.chain.last, ∃ f, R.Admits π.chain.start f ∧ cs = entering F₀ file f π.rolls ∧
      let s := FoldGame.state R f π.chain (π.chain.vals D) (R.draw u)
      s.todo = [] ∧ ∃ v, v * ClaimFold.weight f.S s.γ f.P s.Q = s.claim ∧
        c = ⟨_, f.g (FoldGame.named R π.rolls), s.Q, v⟩

/-- A table, which the inner proof does not read. -/
def anyTable : Table := fun _ => Classical.choice inferInstance
/-- An empty transcript. -/
def idle : Oracle.Chain sorts := .first ⟨0, 0, ⟨[], by simp⟩⟩
/-- The runs of the path, of the fold and of inner proof `c` that the values `w` of the circuit's words give. -/
def native (T : Table) (o : Sub) (w : ℕ → Fields.K) (c : ℕ) : Option (Shown.Play Pinned.Rest) :=
  let F := fixed F₀ file P sol
  let x := o.claim F T
  (Pinned.system (Pinned.names F₀) file o.cls.val).map fun y => chained (Shown.play F o.list
    (pairs T o.list) x.com (x.bundle F w) c ⟨none, 0, 0⟩ y (Tie.placement (P o.cls.val) y.whole.2)
    (regCall limbs F₀ (keys o.list) (pairs T o.list) o.salt)
    (fun t => (Built.tree F₀ (keys o.list) (pairs T o.list) o.salt t).rows) idle idle)
/-- The calls of registration and of those runs, at the inner proof that covers the pair `e`. -/
def challenge (T : Table) (o : Sub) (w : ℕ → Fields.K) (e : Bytes × Bytes) : List Input :=
  calls F₀ T o.list o.salt ((native F₀ file P sol T o w (o.leaf e)).elim [] playCells)
/-- The label of an input with its digest, or with its next chaining value. On all inputs this function has trivial
collisions, such as a round with no call, so only the calls of registration and of the native runs count. -/
def hash (c : Input) := ((proofs F₀ file).system.label c, (proofs F₀ file).system.key c (Built.value limbs c))

/-- What the values `w` give at the pair `e`: the inner proof, the first collision among the calls, and the run of the fold
with the claims that enter it and the claim that the statement holds. -/
def innerProof (T : Table) (o : Sub) (w : ℕ → Fields.K) (e : Bytes × Bytes) : InnerProof :=
  let r := native F₀ file P sol T o w (o.leaf e)
  ⟨o.list, o.salt, o.entry (o.leaf e), o.roll (o.leaf e), r.elim idle (·.inner), r.elim [] playCells⟩
@[inherit_doc innerProof]
def firstClash (A : List Input) : Input × Input :=
  ((A ×ˢ A).find? fun x => x.1 ≠ x.2 ∧ hash F₀ file x.1 = hash F₀ file x.2).getD (idle.last, idle.last)
@[inherit_doc innerProof]
def foldRun (T : Table) (o : Sub) (w : ℕ → Fields.K) (e : Bytes × Bytes) : List Evaluation × FoldRun × Evaluation :=
  let R := foldReader (systems' F₀ file)
  ((native F₀ file P sol T o w (o.leaf e)).bind fun r => (R.fold r.fold.start).map fun f =>
    let msgLists := (List.range f.k).map r.msgList
    (entering F₀ file f msgLists, ⟨challenge F₀ file P sol T o w e, r.fold, msgLists⟩,
      ⟨_, f.g (FoldGame.named R msgLists), Fold.acc limbs embAlg r.σ _⟩)).getD ([], ⟨[], idle, []⟩, ⟨0, 0, 0, 0⟩)

/-- The list is taken, the entry lies in it, and the statement names the entry's addresses, keys and messages. -/
def Names (T : Table) (π : InnerProof) (places : Finset Addr) (signer : Addr → Bytes × Bytes) : Prop :=
  let s := classOf π.list.length
  Taken T π.list ∧ π.entry.Step4 s π.list.length ∧ (∀ m ∈ π.roll, m.length ≤ 207) ∧
    places = (π.entry.indices s).image (fun j => addr (key π.list j)) ∧
    ∀ j ∈ π.entry.indices s, signer (addr (key π.list j)) = (key π.list j, gives π.roll π.entry.bm (s.offset j))

/-- The key at the address `β`, with its message in the inner proof that covers the pair `e`. -/
def Sub.signer (o : Sub) (e : Bytes × Bytes) (β : Addr) : Bytes × Bytes :=
  let j := ((keys o.list).map addr).idxOf β
  (key o.list j, o.message (o.leaf e) j)

/-- The layer below the outer proof. -/
def layers (b : Bound) (S : Salting) : (form (fixed F₀ file P sol) b S).Layers where
  Pf := InnerProof
  In := Input
  Dig := _
  Claim := Evaluation
  Fold := FoldRun
  hash := hash F₀ file
  accepts p x π := S.registered p.2.2 π.list π.salt ∧ S.fits p.2.1 (keys π.list) π.salt ∧
    Names p.1 π x.places x.signer ∧ Runs F₀ file p.1 π x.digest
  holds c := ClaimFold.Holds c.2.1 c.2.2
  folds := Folds F₀ file
  signer := Sub.signer
  proof y := innerProof F₀ file P sol anyTable y.sub y.wit y.pair
  clash p y := firstClash F₀ file (challenge F₀ file P sol p.1 y.sub y.wit y.pair)
  fold p y := foldRun F₀ file P sol p.1 y.sub y.wit y.pair

/-- The lists hold the tables of the inner proofs, and the keys of the twelve systems differ. -/
def Tabled : Prop := (∀ b ∈ Rec.bytes, ∃ c ∈ Inner.pinnedClasses,
  Rec.stackTest (Stack.wants c.2) c.1.n b (file b) = true) ∧ Set.InjOn (Pinned.names F₀) {b | b ∈ Rec.bytes}
/-- The three tests on the lists and placements pass, the keys of the twelve systems differ, and registration runs
ExpandA. The program run/AggregateLists.lean runs the tests on the files of the build, with planted faults, and run/aggregate-kernel-ring.sh proves them in
modules that it generates. The record of a pass is run/aggregate-kernel-ring.last.
Further rows in the lists would only narrow the relation, and could empty it. The test `Tie.exact`, which only the program runs, shows that the files hold none. -/
def Premises : Prop :=
  Pinned.Passed file P ∧ Set.InjOn (Pinned.names F₀) {b | b ∈ Rec.bytes} ∧ F₀.eA = Aggregate.Built.expand

/-- **The outer circuit checks inner proofs faithfully.** Where the relation holds, each asserted pair lies in an inner
proof that the native verifier accepts, unless the witness shows a collision or a false fold. -/
def Fidelity : Prop := ∀ F₀ file P sol b S, Premises F₀ file P → (layers F₀ file P sol b S).Faithful

/-- **So a winner of the inner game,** classical or quantum, has an accepted inner proof, a collision of the inner hash or a
false fold. Each case includes the game's own win, and in the first the inner statement is false unless the trapdoor is wide. -/
def Below : Prop := ∀ F₀ file P sol b S Z, Premises F₀ file P → let L := layers F₀ file P sol b S
  Aggregate.Form.inner Z ≤ L.decided Z ∧ (L.cases Z).1 ≤ 1 / 2 ^ 2800 + L.unsound (Z.map fun _ _ => L.below)

/-- **The collision term names a real target** on the permutation of the inner hash, as for the module form. The other
two terms have no such target. -/
def RealTarget : Prop := ∀ F₀ file P sol b S, Premises F₀ file P → let L := layers F₀ file P sol b S
  ∀ h y, Candidate.Passes y h → L.Collides (L.clash h.public y) →
    Aggregate.Built.Target (challenge F₀ file P sol h.table y.sub y.wit y.pair)

/-- The bad event in a record of calls of the inner hash: a collision, an accepted inner proof with no good table
behind it, or an accepted fold with a false input. -/
abbrev Bad (D : DB Input sorts.Val) : Prop := FoldGame.Miss (foldReader (systems' F₀ file)) (proofs F₀ file) D

/-- **Each of the three cases is the bad event,** among the calls that registration and the native runs make. -/
def Events : Prop := ∀ F₀ file P sol b S, Premises F₀ file P →
  let F := form (fixed F₀ file P sol) b S
  let L := layers F₀ file P sol b S
  ∀ (p : F.Public) (y : F.Candidate), let x := (L.below y).1
    (L.accepts p x (L.below y).2 ∧ ¬ ∃ X, digest.Opens p.1 x.places x.digest X ∧ ∀ β ∈ x.places,
      Valid _ (x.signer β).1 (x.signer β).2 (F.unpack (x.signer β).1 (x.signer β).2 (X β))) ∨
    L.Collides (L.clash p y) ∨ L.Misfolds (L.fold p y) →
    Bad F₀ file (asked limbs (challenge F₀ file P sol p.1 y.sub y.wit y.pair))

/-- **The challenger's calls are rooted** at the salt of a submission that passes. So `Events` speaks of rooted calls. No
theorem joins the event among them to `IdealHash`. -/
def Chained : Prop := ∀ F₀ file P sol b S, Premises F₀ file P → ∀ (h : (form (fixed F₀ file P sol) b S).Held) y,
  Candidate.Passes y h →
    Aggregate.Built.Rooted (Built.saltOf y.sub.salt) (challenge F₀ file P sol h.table y.sub y.wit y.pair)

/-! ## What the circuit forces, and what holds outside the bad event -/

/-- **What the outer relation forces** at the inner proof that covers a pair: an accepted inner proof, a collision among
the calls, or a false fold. -/
def Forces : Prop := ∀ F₀ file P sol, Premises F₀ file P → ∀ T (o : Sub) w e, Taken T o.list →
  Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) T) w → o.leaf e < kOf o.cls →
  Runs F₀ file T (innerProof F₀ file P sol T o w e) (Ring.read (shownWords (fixed F₀ file P sol) o.cls w (o.leaf e))) ∨
    (proofs F₀ file).system.ST (asked limbs (challenge F₀ file P sol T o w e)) ∨
    let x := foldRun F₀ file P sol T o w e
    Folds F₀ file x.1 x.2.1 x.2.2 ∧ ClaimFold.Holds x.2.2.2.1 x.2.2.2.2 ∧ ∃ c ∈ x.1, ¬ ClaimFold.Holds c.2.1 c.2.2

/-- **Outside the bad event,** an accepted inner proof has a good table on the registered rows of its shard, and an
accepted fold with a true output has true inputs. -/
def Outside : Prop := ∀ F₀ file, Tabled F₀ file →
  (∀ T π digest, Taken T π.list → (∀ m ∈ π.roll, m.length ≤ 207) → Runs F₀ file T π digest →
    ¬ Bad F₀ file (asked limbs (calls F₀ T π.list π.salt π.calls)) → ∃ clear table,
      let S := Built.shard F₀ (keys π.list) (pairs T π.list) π.entry.t
      let l : Decode.InnerStmt := ⟨Built.rowsOf F₀.eA S, π.entry.bm, gives π.roll π.entry.bm, clear⟩
      Decode.Derived F₀.eA S l ∧ l.Good table ∧ digest = Ring.read clear) ∧
  ∀ cs π c, Folds F₀ file cs π c → ClaimFold.Holds c.2.1 c.2.2 → ¬ Bad F₀ file (asked limbs π.calls) →
    ∀ c ∈ cs, ClaimFold.Holds c.2.1 c.2.2

/-- **The classical bound at the built circuit,** with the inner game split into the three cases of `Below`. They explain
the assumption and do not weaken it. Each reduction draws all 2^64 streams. -/
def Joined : Prop := ∀ F₀ file P sol b S U n (A : (form (fixed F₀ file P sol) b S).Adversary U), sol.Ok →
  Premises F₀ file P → Hashes A n →
  let L := layers F₀ file P sol b S
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let Z (u : Fin U) := Aggregate.Form.player A.machine (aim u) (· = u)
  advantage A.machine ≤ Aggregate.Outer.error n +
    ∑ u, (Streams.lweOf source (Aggregate.Form.tester A.machine (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))) +
      (mldsa65 real b).euf .closed (Aggregate.Form.forger A.machine (aim u) (· = u) u) + L.decided (Z u))

/-- **The same for quantum adversaries.** The reductions are classical runs beside the compressed oracle that draw the
table whole, and at `shown` the salt function, where the terms bound nothing. `Readers` names quantum programs, and `Below`
applies to their players. The three cases have no reduction. -/
def JoinedQuantum : Prop := ∀ F₀ file P sol b S U W [Fintype W] K, let F := fixed F₀ file P sol; let G := form F b S
  ∀ [Fintype G.proof.In] [AddCommGroup G.proof.Out] (A : Quantum.Adversary G U W K) q d n (a e : ℝ), 0 < a → 0 < e →
    sol.Ok → Premises F₀ file P → A.Meets q d n →
    let M := A.machine ((Outer.core F).keyed cv).extract
    let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    advantage A.shadow.machine ≤ Aggregate.Outer.quantumError a e q d n +
      ∑ u, (Streams.lweOf source (Aggregate.Form.tester M (aim u) (· = u) (Outer.Relation F)) +
        (mldsa65 real b).euf .closed (Aggregate.Form.forger M (aim u) (· = u) u) +
        (layers F₀ file P sol b S).decided (Aggregate.Form.player M (aim u) (· = u)))

open Aggregate.Lazy in
/-- **The same on demand.** It has content at `onRequest`, where `OnDemand` and `OnRequest` give the counts. -/
def JoinedOnDemand : Prop := ∀ F₀ file P sol b S U n (B : Reader (form (fixed F₀ file P sol) b S) U), sol.Ok →
  Premises F₀ file P → Hashes B.whole n →
  let L := layers F₀ file P sol b S
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let Q := Streams.pointwise source Addr
  let Z (u : Fin U) := Aggregate.Lazy.player named B (aim u) (· = u)
  advantage B.whole.machine ≤ Aggregate.Outer.error n + ∑ u, (Lazy.lwe _ (Lazy.mix (ring 4096) 0 (Streams.written source
      (Aggregate.Lazy.tester Q named B (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))))) +
    (mldsa65 real b).euf .closed (Aggregate.Lazy.forger Q named B (aim u) (· = u) u) + L.decided (Z u))

/-- **The bad event under an ideal hash.** Let the inner hash be a uniform function of whole inputs, and let a program
make `q` calls in superposition in `d` layers and `n` classical calls, the challenger's calls (up to 2^25) among them.
The circuit evaluates a fixed hash, which an adversary computes with no counted call, so this bound is evidence for the
assumption on the inner game and no theorem joins it to the bound on forgers.
On the built hash `Bad` holds after two free calls, such as a round and its second call from the middle capacity. So the
bound is evidence for rooted calls alone (`Chained`), and it does not model the permutation below the hash. -/
def IdealHash : Prop := ∀ F₀ file, Tabled F₀ file →
  ∀ (Mem : Type) [Fintype Mem] [Fintype Input] [Fintype sorts.Val] k (A : Prog Input sorts.Val Mem k) ψ (q d n : ℕ),
    A.Caps q d n → mass ψ = 1 →
    (q = 0 → A.prob ψ (Bad F₀ file) ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
    ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ (Bad F₀ file) ≤ yBound InnerGame.nums q d n (n / 2 ^ 218) a e ^ 2

end Aggregate.RingForm
