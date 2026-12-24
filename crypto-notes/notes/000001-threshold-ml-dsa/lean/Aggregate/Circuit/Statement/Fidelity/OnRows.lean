import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Inner.Statement.Game
/-! # Rows of the outer circuit that runs the inner verifier

This module treats the circuit of the outer relation (section 8 of specs/moraine-two-layer.md) and states the parts that depend on the
digest, the key table's rows or the count of 64 spare slots. It builds the `Head` of an inner proof's statement, and
it defines the reader of inner proofs, its game, and a play with the rules that it obeys. It states what the rows of
one inner verifier force on a run, and the tests `Tested`
that the list of systems
and the domains of the inner hash
must pass. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.InnerGame

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Events
open Aggregate.Iop.Fidelity.Ran hiding sizes Forces
open Aggregate.Iop.Fidelity.Shown hiding game Play Ruled Ok
open Aggregate.Iop.InnerGame (Labels nums wordOfCell)
open Aggregate.Iop.Mod.InnerGame (Head Reader trees IsC0 reading foldGame Miss)

namespace Aggregate.Iop.Mod.Fidelity

open Aggregate.Iop.Fields (K E4)

/-- This builds the `Head` of an inner proof's statement from the size class `c`, the bitmap `bm`, the count `s` and the
digest words `clear`. It keeps the class's parameters, its tables and its set `c.ids₁` of column numbers of group 0,
and it takes the set offsets from the bitmap. It reads digest word `a` as a 64-bit vector, with zero past the end of
the list. -/
noncomputable def head (c : Ran.Class) (bm : List K) (s : ℕ) (clear : List K) : Head :=
  ⟨c.pins, c.tabs, c.indices bm, s, c.ids₁, fun a => BitVec.ofNat 64 (num (clear.getD a 0))⟩

/-- Lists the trees of the inner proof with statement `Z`, with their labels dropped. For each tree it gives the log of
its cap's size, its steps and its row length. -/
noncomputable def sizes (Z : Statement) : List (ℕ × List ℕ × ℕ) :=
  let T : Sorts := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
  (trees (T := T) ⟨fun _ => (), fun _ => (), (), ()⟩ Z).map fun t => (t.capLog, t.steps, t.rowLen)

/-- Claims what the rows of one inner proof force for the run `t`. The count `t.s` lies below 2^(n + 1), and the bitmap,
message digest, commitment, digest words and spare list have their lengths. Cap 0 is `com` without its first word, cap
1 has the size of tree 1's cap, and each opened row opens on its tree under `salt`. Start the transcript from the
class's tag, the first words and cap 1. Then, for every message list whose message table has the hinted value `Mv`,
and for any trees that hold these caps and opened rows, `innerQ` runs along the steps `ss` to some output, and if the
five claims on fixed tables hold on the entries `key`, every claim in that output holds. -/
def Forces {R : Type} [Field R] [Algebra K R] (X : Model K R) (c : Ran.Class) (ss : List (Step K))
    (MU M Cz : ℕ) (key : List (Entry E4)) (salt : ℕ → K) (com bm dg : List K) (t : Ran.Run) : Prop :=
  let h := head c bm t.s t.clear
  t.s < 2 ^ (c.pins.n + 1) ∧ bm.length = 2 ^ c.pins.n / 64 ∧ dg.length = 7 ∧
  com.length = 1 + 7 * 2 ^ c.pins.capLog ∧ t.cap 0 = com.drop 1 ∧ t.clear.length = c.clear ∧
  t.spare.length = c.spare ∧ (∃ tr ∈ (sizes (h.on [] 0))[1]?, (t.cap 1).length = 7 * 2 ^ tr.1) ∧
  (∀ o ∈ t.opened, ∃ tr ∈ (sizes (h.on [] 0))[o.tree]?, Ran.Opens X c salt tr (t.cap o.tree) o) ∧
  let m := started X salt (Fields.word c.tag) (c.first com bm dg t) (t.cap 1)
    ∀ (ρ : MsgList) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row),
      MM c.pins.n (Scheme.word ρ) t.left.zo t.left.zc = t.left.Mv → e.cap = t.cap →
      (∀ o ∈ t.opened, e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0) →
      ∃ out, RunsQ X e (innerQ wd e4 (h.on ρ 0)) ss m out t.last ∧
        ((∀ i < 5, ClaimFold.Holds (entrySum MU M key) (claim MU M Cz c.pins.n 0 t.left i)) →
          ∀ x ∈ out, x.Holds (h.on ρ 0).old.data)

variable {β : Type} (ys : List (Shown.System β)) (d : Doms)

/-- This gives the `Head` of the start input `st` under the kind `y`, with the size class `y.cls`. It cuts the bitmap and
the digest words out of the words of the input's message, at the positions that the kind fixes. It reads the count s
as the number in the word at position `y.atS`. -/
noncomputable def headAt (y : Shown.Kind) (st : Start sorts) : Head :=
  let w := y.words 0 st.msg
  head y.cls (cut w (y.cls.before.length + y.coms) y.bms) (num (w.getD y.atS 0))
    (cut w y.atClear y.cls.clear)

/-- For a start input with a kind in `ys`, this reader of inner proofs gives `headAt`, reads `innerQ` on a given message
list along the kind's steps, and applies `reread` with the kind's cuts. For any other start input, it gives no `Head`
and its run ends at once with `none`. It reads digests, labels, items, streams and caps as `Shown.innerReader` does. -/
noncomputable def innerReader : Reader sorts (List (List K)) (Fin 224 → K) :=
  let L := Shown.innerReader ys d
  { head := fun st => (kindOf ys st).map fun y => headAt y st
    q := fun st ρ => (kindOf ys st).elim (.done none) fun y => reread (readQ (innerQ
      (wordOfCell (foldReader ys)) e4 ((headAt y st).on (ρ.map Subtype.val) 0)) y.steps y.len) y.cuts
    dg := L.dg, labels := L.labels, items := L.items, stream := L.stream, caps := L.caps
    e4 := e4, fill := default }

@[inherit_doc innerReader]
noncomputable def game : Game sorts := innerGame (innerReader ys d) (foldReader ys) (base d)

/-- `Cut y ch` says that the rounds of the chain `ch`, read from the first, match the entries of `y.cuts` one to one. In
each round, the last message, read in reverse, holds one call for each number in the matching entry. Each call equals
`fill` of its first words, as many as that number, so every later word of the call is zero fill. -/
def Cut (y : Shown.Kind) (ch : Chain sorts) : Prop :=
  List.Forall₂ (fun (c : Chain sorts) (cut : List ℕ) => let u := (WalkGame.lastMsg c).1.reverse
    u.length = cut.length ∧ (List.zipWith List.take cut u).map Shown.fill = u) ch.prefixes.reverse y.cuts

/-- Holds a play of the game. It has the data of `Shown.Play`, and `keys`, the shard's keys and their matrices. It also
has `trap`, a trapdoor. -/
structure Play (β : Type) extends Shown.Play β where
  keys : Shard
  trap : Trapdoor

variable (eA : Entries.Expand) (D : Compressed.DB (Cell sorts) sorts.Val) (p : Play β)

/-- Builds the statement of inner proof `c` as the validity and correctness tests read it. It takes the header from the
size class, the bitmap of `c`, and the count s and digest words that the inner verifier absorbs in the recording. It
places this header on the messages of the message list of `c` and on the key table's rows `p.rows`. -/
noncomputable def Play.statement : Statement :=
  let t := (p.y.whole.1.1[p.c]?).map fun l => p.y.ran (Shown.unit p.u) p.σ l.left
  (head p.y.kind.cls (p.bm p.c) (t.elim 0 (·.s)) (t.elim [] (·.clear))).on
    ((p.msgList p.c).map Subtype.val) p.rows

/-- States the rules of the game and the registration calls. `system` says that the system is listed, that its levels
equal the call's depth and that `c` is below k. `entries` says that each entry names a shard below 2^depth that has a
commitment, sets 1 to 2^nu - 64 offsets and has one message for each set offset, and that its message digest is the
hash of its message list's code. `root` says that the tree over the shards hashes to `p.root`, and `reg` says that an
admitted start whose commitment is its input hashes to the call's words and gives the key table's rows that the reader
reads. `derived` says that the statement derives from the shard's keys. -/
structure Ruled : Prop where
  system : p.y ∈ ys ∧ p.y.levels = p.call.depth ∧ p.c < p.y.pinned.k
  entries : ∀ c < p.y.pinned.k, let m := #(p.y.kind.cls.indices (p.bm c))
    p.shard c < 2 ^ p.call.depth ∧ p.call.com (p.shard c) ≠ none ∧ 1 ≤ m ∧
    m ≤ 2 ^ p.y.pinned.ln - 64 ∧ (p.msgList c).length = m ∧
    digOf (game ys d) D p.call.salt (base d).msgLab ((base d).code (p.msgList c)) = some (p.dg c)
  root : regDig (game ys d) D p.call p.call.depth 0 = some p.root
  reg : p.y.kind.Admits p.inner.start →
    p.call.com (p.shard p.c) = some (input (p.y.kind.pre.map Fields.word ++
      cut (p.y.kind.words 0 p.inner.start.msg) p.y.kind.cls.before.length p.y.kind.coms)) →
    let w := p.call.word (p.shard p.c)
    (Hashed (game ys d) D (.first p.inner.start) fun x =>
      if (game ys d).isCom p.inner.start x then some (w x) else none) ∧
    IsC0 (wordOfCell (foldReader ys)) ((headAt p.y.kind p.inner.start).on [] p.rows)
      ((reading (innerReader ys d) (foldReader ys)).rows p.inner.start (fun x => {w x}) 0)
  derived : Derived pinned eA p.keys p.statement.l

/-- Says that the rows of the inner verifier of system `y` force a run. This holds for every `u`, `σ`, message digest,
commitment and bitmap, whenever the message digest has 7 words and every input is a word. Then some record `L` of the
claims that an inner proof leaves gives the output's five claims, slot point, row point and value `Mv`. Also `Forces`
holds for the recorded run with `L`, under the statement's salt words. -/
def Forced (y : Shown.System β) : Prop :=
  let s := y.pinned
  ∀ u σ dg com bm, Spec (Shown.unit u) σ (y.verify dg com bm) fun o =>
    dg.length = 7 → (∀ a ∈ dg ++ com ++ bm, IsWord σ a) → ∃ L : InnerClaims E4,
      o.claims.map (fun x => (x.1.map (Walk.val embAlg σ), Walk.val embAlg σ x.2)) = (List.range 5).map (fun i =>
        let c := claim s.MU s.M s.Cz s.ln 0 L i; (List.ofFn c.1, c.2)) ∧
      o.slot.map (Walk.val embAlg σ) = (List.range s.ln).map L.zo ∧
      o.row.map (Walk.val embAlg σ) = (List.range 20).map L.zc ∧ Walk.val embAlg σ o.value = L.Mv ∧
      Forces (Shown.unit u) y.kind.cls y.kind.steps s.MU s.M s.Cz s.key
        (fun i => σ (stmt (16 + i))) (com.map (vk σ)) (bm.map (vk σ)) (dg.map (vk σ))
        { y.ran (Shown.unit u) σ o with left := L }

/-- Tests the kind `y`. Its size class is pinned, its identifiers fit, its tag lies below 2^16 and is not 65534, and its
tree tags and domains equal those of `d`. Its steps are sound and start at draw 0. For every bitmap, count below 2^(n
+ 1), digest words and message list, the steps make the inner proof's rounds, place each later cap in the round of its
tree, and follow `innerQ`. -/
def KindOk (y : Shown.Kind) : Prop :=
  let c := y.cls
  (c.pins, c.tabs) ∈ pinnedClasses ∧ c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) ∧
  c.tag < 2 ^ 16 ∧ c.tag ≠ 65534 ∧ c.treeTag = d.tag ∧ c.leaf = d.leaf ∧ c.node = d.node ∧
  c.regLeaf = d.regLeaf c.pins.n ∧ c.regNode = d.regNode c.pins.n ∧ Sound y.len y.steps ∧
  (lead y.steps).1 = 0 ∧ ∀ bm s clear ρ, s < 2 ^ (c.pins.n + 1) →
    let Z := (head c bm s clear).on ρ 0
    Walk.rounds y.steps = InnerGame.innerRounds Z.old ∧
    (∀ b : Labels sorts, (sites 0 y.len y.steps).map (fun x => (x.1, x.2.1)) =
      ((trees b Z).zipIdx.drop 2).map fun t => (t.2, t.1.round)) ∧
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K), FollowsQ (innerQ wd e4 Z) y.steps

/-- Holds the tests on the list of systems. `systems` says that each system's parameters pass, that Cz + 24 is at most
911, that its nu equals its size class's nu, and that `KindOk` and `Forced` hold. `keys` says that two systems with
one key have equal pinned parameters, and `kinds` says that a start input admits one kind at most. `doms` says that
the domains fit in 24 bits and differ from the domain of message lists. -/
structure Tested : Prop where
  systems : ∀ y ∈ ys, y.pinned.Ok ∧ y.pinned.Cz + 24 ≤ 911 ∧ y.pinned.ln = y.kind.cls.pins.n ∧
    KindOk d y.kind ∧ Forced y
  keys : ∀ y ∈ ys, ∀ y' ∈ ys, y.pinned.name = y'.pinned.name → y.pinned = y'.pinned
  kinds : ∀ y ∈ ys, ∀ y' ∈ ys, ∀ st, y.kind.Admits st → y'.kind.Admits st → y.kind = y'.kind
  doms : d.msgList < 2 ^ 24 ∧ ∀ x, (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
    x < 2 ^ 24 ∧ x ≠ d.msgList

end Aggregate.Iop.Mod.Fidelity
