import Aggregate.Built.Statement.Keys
import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Circuit.Statement.Fidelity.OnRows
import Aggregate.Circuit.Statement.Fidelity.OneMessage
import Aggregate.Circuit.Statement.Fidelity.OneMessagePinned
import Aggregate.Circuit.Statement.Fidelity.StackMeaning
import Aggregate.High.Statement.Recorder
import Aggregate.High.Statement.Systems
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.KeyLists Aggregate.Iop.OneMessageFold

/-!
# The layer below the outer proof near category 3

The matrices of the four outer systems come from the pinned lists `file` with the placements `P`, and the root of a key
list comes from the hash that the circuit evaluates. This file defines registration, the inner proof and the fold as
native verifiers, and the runs that the values of the circuit's words give. It states what the outer relation forces.
The statements take three tests on the lists, which stay premises here. The program run/AggregateLists.lean runs them on the files of the build, and
run/aggregate-kernel-ring.sh proves them there in the kernel, in modules that it generates. The record of a pass is run/aggregate-kernel-ring.last.
-/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Digest.Family
open Aggregate.Iop.Fidelity.OneMessage (System Admits head message atCom foldReader game)
open Aggregate.Iop.Fidelity.Shown (sorts input cut)
open Aggregate.Iop.Fidelity.Built (asked value hashed cell chainOf saltOf rowsOf)
open Aggregate.Iop.Fidelity.PinsTie (classes doms)
open Aggregate.Iop.Fidelity.Pinned (Rest opened)
open Aggregate.Iop.Fidelity.Tie (read mats addrOf)
open Aggregate.Iop.Mod.Fidelity (Cut)
open Aggregate.Iop.KeyLists (Lst Addr Salt Vals wd half)
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.Fields (K E4)
open Common (Bytes)

variable (F₀ : Fixed) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert)

/-! ## Systems and tests -/

/-- The system bytes, and the keys of the systems as digests. -/
def bytes : List ℕ := [61, 63, 93, 95]
@[inherit_doc bytes] def names (b : ℕ) : sorts.Dig := fun i => word (F₀.key (Fin.ofNat _ b) i).val
/-- The system of a byte: its fold on the entries of its list, and its class of inner proof. -/
def below (b : ℕ) : Option (OneMessage.System Rest) :=
  (Rec.circuitOf b).bind fun y => (classes.find? fun x => x.c.n = y.c.n).bind fun x => (Tie.read (file b)).map fun L =>
    { pinned := ⟨names F₀ b, y.S.mu, y.S.m, y.cz, y.c.n, 1, Stack.keyOf L,
        univ.filter fun k => zOf y.S.mu y.S.m y.cz k = none⟩
      kind := OneMessagePinned.kind { x with c := y.c }, levels := 0, verify := All.verifyRing ops Q.limb y 0
      ran := fun X σ _ o => Top.runOf X embAlg σ (y.c.top false y.S) (opened σ) o.rest }
/-- The four systems, the game of their inner proofs, and that game with the fold of claims. -/
def belows : List (OneMessage.System Rest) := bytes.filterMap (below F₀ file)
@[inherit_doc belows] abbrev proofs := game (belows F₀ file) doms
@[inherit_doc belows] abbrev withFold := foldGame (foldReader (belows F₀ file)) (proofs F₀ file)

/-- The test that a list holds the tables `W` of the inner proof. -/
def stackTest (W : List Stack.Want) (ln byte : ℕ) (l : List UInt8) : Bool :=
  match Rec.lays.lookup byte, Rec.circuitOf byte, Tie.read l with
  | some ly, some x, some L => x.c.n = ln && x.S.mu = ly.MU && x.S.m = ly.M && Stack.listOk W ly ln x.cz L
  | _, _, _ => false
/-- The lists hold the tables of the inner proofs, and the keys of the systems differ. -/
def Tabled : Prop := (∀ b ∈ bytes, ∃ c ∈ pinnedClasses, stackTest (Stack.wants c.2) c.1.n b (file b) = true) ∧
  Set.InjOn (names F₀) {b | b ∈ bytes}
/-- Besides, the recording of the circuit stands in the matrices of table 0, and it hashes short inputs. Further rows would
only narrow the relation, and could empty it. The test `Tie.exact`, which is run beside these, shows that the files hold none. -/
def Premises : Prop := Tabled F₀ file ∧
  ∀ b ∈ bytes, Rec.tie b (file b) (P b) (Rec.recording ops Q.limb b) = true ∧ Rec.small b = true

/-! ## Registration -/

/-- An input of the inner hash, with its salt and label. -/
abbrev Input := Cell sorts
/-- The key that fills the places past the list. -/
def absent : Bytes := Fips204.real.h ("aggregate/absent-key".toList.map fun c => .ofNat _ c.toNat) 1952
section
variable (ks : List Bytes) (ps : List Vals) (σ : Salt)
/-- The keys with their pairs, their tree of rows, and the descriptor whose hash is the root. -/
def shard : Decode.Shard :=
  ⟨ks.length, fun i => ks.getD i [], absent, fun i => KeyLists.half (ps.getD i 0) 0, fun i => KeyLists.half (ps.getD i 0) 4096⟩
@[inherit_doc shard] def tree : Built.Tree :=
  ⟨(classes.find? fun x => x.c.n = places ks.length).getD ⟨Pins.c8, pins8, Tables.tabs8⟩,
    rowsOf Built.expand (shard ks ps), Built.saltOf σ⟩
@[inherit_doc shard] def descriptor : List K := (tree ks ps σ).descriptor limbs ks.length
/-- The calls of registration. -/
def regCells : List Input := cell (Built.saltOf σ) 0 0x1d (descriptor ks ps σ) :: (tree ks ps σ).cells limbs
end
/-- The instance: the root comes from the circuit's own hash, and the matrices from the lists. -/
def fixed : Fixed :=
  { F₀ with
    root := fun ks ps σ i => KeyLists.wd (Ran.num ((hashed limbs (Built.saltOf σ) 0 0x1d (descriptor ks ps σ)).getD i 0))
    Ms := fun b => (Tie.read (file b.val)).elim (F₀.Ms b) mats }
/-- The calls of registration on a list, then the calls `more`, cut at 2^25. -/
def calls (T : Table) (l : Lst) (σ : Salt) (more : List Input) : List Input :=
  (regCells (keys l) (pairs T l) σ ++ more).take (2 ^ 25)

/-! ## The native verifiers -/

/-- The shown part of a digest, from the words `clear` of the 16 spare slots. -/
def shownPart (clear : ℕ → ℕ → BitVec 64) : Value (shown 1024) := .of fun t _ => .of fun v =>
  (t.elim (fun _ => Decode.c1) (fun _ => Decode.c2) (fun i =>
    if 144 ≤ i ∧ i < 240 ∨ 352 ≤ i ∧ i < 400 ∧ v.val % 16 < 11 then clear (v.val % 16) i else 0) (v.val / 16) : ℤ)

/-- An inner proof: the list and its salt, the signers and the message, the transcript, and the verifier's calls. -/
structure InnerProof where
  list : Lst
  salt : Salt
  signers : Finset ℕ
  msg : Bytes
  chain : Chain sorts
  calls : List Input

/-- The transcript is one of a pinned system of the list's class, under the list's salt and on its registered
commitment, and its rounds have the calls of that class. It names the signers, the message and the digest. The native
verifier accepts it, with its deferred claims true. -/
def Runs (T : Table) (π : InnerProof) (digest : Value (shown 1024)) : Prop :=
  let st := π.chain.start
  ∃ b ∈ bytes, ∃ y ∈ below F₀ file b, y.pinned.ln = places π.list.length ∧ Admits y.kind st ∧ Cut y.kind π.chain ∧
    st.salt = Built.saltOf π.salt ∧ descriptor (keys π.list) (pairs T π.list) π.salt =
      y.kind.pre.map word ++ cut (y.kind.words 0 st.msg) (atCom y.kind) y.kind.coms ∧
    (head y.kind st).M.bm = π.signers ∧ message y.kind st = π.msg ∧ digest = shownPart (head y.kind st).clear ∧
    ∃ opened, (withFold F₀ file).Accepted (asked limbs (calls T π.list π.salt π.calls))
      ⟨π.chain, [], (tree (keys π.list) (pairs T π.list) π.salt).word limbs, opened⟩

/-- A claim on the value of a table at a point. -/
abbrev Evaluation := Σ n : ℕ, ((Fin n → E4) → E4) × (Fin n → E4) × E4
/-- A run of the fold: its calls and its transcript. -/
structure FoldRun where
  calls : List Input
  chain : Chain sorts
/-- The claims that enter the fold `f`, on the table of the system's matrices. -/
def entering (f : Fold sorts E4) : List Evaluation := List.ofFn fun j => ⟨_, f.g, f.P j, f.v j⟩
/-- The native verifier of the fold runs to its end, and leaves the claim `c`. -/
def Folds (cs : List Evaluation) (π : FoldRun) (c : Evaluation) : Prop :=
  let R := foldReader (belows F₀ file)
  let D := asked limbs π.calls
  ¬ (proofs F₀ file).inner π.chain.start ∧ (withFold F₀ file).Tied D ⟨π.chain, [], default, fun _ => none⟩ ∧
    ∃ u ∈ D π.chain.last, ∃ f, R.Admits π.chain.start f ∧ cs = entering f ∧
      let s := state R f π.chain (π.chain.vals D) (R.draw u)
      s.todo = [] ∧ ∃ v, v * ClaimFold.weight f.S s.γ f.P s.Q = s.claim ∧ c = ⟨_, f.g, s.Q, v⟩

/-! ## The runs that the circuit's words give -/

/-- A system, what its circuit holds of the inner proof, the fold's transcript, and the value of each variable. -/
structure Native where
  y : OneMessage.System Rest
  held : Rec.Held Q Rest
  last : Tr Q
  σ : ℕ → K
/-- The circuit of the byte `b` on the words `w`. -/
def native (b : Cls) (w : ℕ → K) : Option Native :=
  (below F₀ file b.val).bind fun y => (Rec.circuitOf b.val).bind fun c => (systems.lookup b.val).bind fun z =>
  (Rec.lays.lookup b.val).map fun ly => let r := (Rec.whole ops Q.limb c {}).1
    ⟨y, r.1, r.2, fun v => w (z.2.ly.phys (addrOf ly (P b.val) v))⟩
namespace Native
variable (n : Native) (s : sorts.Salt)
/-- The run of the inner verifier, its transcript and that of the fold under the salt `s`, and all their calls. -/
def run : Ran.Run := n.y.ran limbs n.σ [] n.held.left
@[inherit_doc run] def proof : Chain sorts := chainOf limbs s n.y.kind.cls.tag n.run.last
@[inherit_doc run] def fold : Chain sorts := chainOf limbs s 65534 (view limbs n.σ n.last)
@[inherit_doc run] def cells : List Input :=
  ((n.proof s).prefixes ++ (n.fold s).prefixes).map Chain.last ++ cell s 0 0x1d (n.held.hashed.map (vk n.σ)) ::
    n.run.opened.flatMap fun o =>
      cell s 1 (n.y.kind.cls.doms o.tree).1 o.row :: o.kids.map (cell s 1 (n.y.kind.cls.doms o.tree).2)
end Native

/-- An empty transcript. -/
def idle : Chain sorts := .first ⟨0, 0, ⟨[], by simp⟩⟩
/-- What the words `w` give: the inner proof, the calls of registration and of the native runs, and the run of the fold
with the claims that enter it and the claim that the statement holds. -/
def innerProof (o : Sub) (w : ℕ → K) : InnerProof :=
  let r := native F₀ file P o.seen.cls w
  ⟨o.list, o.salt, o.seen.signers, o.msg, r.elim idle (·.proof (Built.saltOf o.salt)), r.elim [] (·.cells (Built.saltOf o.salt))⟩
@[inherit_doc innerProof]
def challenge (T : Table) (o : Sub) (w : ℕ → K) : List Input :=
  calls T o.list o.salt (innerProof F₀ file P o w).calls
@[inherit_doc innerProof]
def foldRun (T : Table) (o : Sub) (w : ℕ → K) : List Evaluation × FoldRun × Evaluation :=
  ((native F₀ file P o.seen.cls w).bind fun r => let ch := r.fold (Built.saltOf o.salt)
    ((foldReader (belows F₀ file)).fold ch.start).map fun f =>
      (entering f, ⟨challenge F₀ file P T o w, ch⟩, ⟨_, f.g, Fold.acc limbs embAlg r.σ _⟩)).getD
    ([], ⟨[], idle⟩, ⟨0, 0, 0, 0⟩)

/-- The bad event in a record of calls of the inner hash: a collision, an accepted inner proof with no good table
behind it, or an accepted fold with a false input. -/
abbrev Bad (D : Compressed.DB Input sorts.Val) : Prop := Miss (foldReader (belows F₀ file)) (proofs F₀ file) D

/-! ## The claims -/

/-- **What the outer relation forces:** an accepted inner proof, a collision among the calls, or a false fold. -/
def Forces : Prop := ∀ F₀ file P, Premises F₀ file P → ∀ T (o : Sub) w, Taken T o.list →
  Relation (fixed F₀ file) (o.claim (fixed F₀ file) T) w →
  Runs F₀ file T (innerProof F₀ file P o w) o.seen.value ∨
    (proofs F₀ file).system.ST (asked limbs (challenge F₀ file P T o w)) ∨
    let x := foldRun F₀ file P T o w
    Folds F₀ file x.1 x.2.1 x.2.2 ∧ ClaimFold.Holds x.2.2.2.1 x.2.2.2.2 ∧ ∃ c ∈ x.1, ¬ ClaimFold.Holds c.2.1 c.2.2

/-- **Outside the bad event,** an accepted inner proof has a good table on the registered rows, and an accepted fold
with a true output has true inputs. -/
def Outside : Prop := ∀ F₀ file, Tabled F₀ file →
  (∀ T π digest, Taken T π.list → π.msg.length ≤ 207 → Runs F₀ file T π digest →
    ¬ Bad F₀ file (asked limbs (calls T π.list π.salt π.calls)) → ∃ clear table,
      let S := shard (keys π.list) (pairs T π.list)
      let l : Decode.InnerStmt := ⟨rowsOf Built.expand S, π.signers, fun _ => π.msg, clear⟩
      Decode.Derived Built.expand S l ∧ l.Good table ∧ digest = shownPart clear) ∧
  ∀ cs π c, Folds F₀ file cs π c → ClaimFold.Holds c.2.1 c.2.2 → ¬ Bad F₀ file (asked limbs π.calls) →
    ∀ c ∈ cs, ClaimFold.Holds c.2.1 c.2.2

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

end Aggregate.High
