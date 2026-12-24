import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Inner.Statement.OneMessageFold
import Aggregate.Inner.Statement.OneMessageGame
/-! # Readers and tests on the rows of the outer circuit, for one message

This module treats a variant of the outer relation
(section 8 of specs/moraine-two-layer.md) in which all
signers sign one message, the inner transcript absorbs
the words of that message at its start, and the fold
takes five claims for each inner proof. It defines the
message words, the systems, and the readers that parse
the transcripts of the inner proof and of the fold of
claims into a game of inner proofs. It states what the
rows of one inner verifier force on a run (`Forces`,
`System.Forced`), and the tests `Ok` that the list of
systems and the domains of the inner hash must pass. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Aggregate.Iop.OneMessageFold Aggregate.Iop.OneMessageInner

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessage

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.Fidelity.Shown Aggregate.Iop.InnerGame Aggregate.Iop.Events
open Aggregate.Iop.Fields (K E4)

/-- `words m` is words(M') of section 4 of specs/moraine-two-layer.md. It lists the 27 words of the message `m`, each read as an element
of `K`. -/
noncomputable def words (m : List Octet) : List K :=
  (selWords m).map fun w => Fields.word w.toNat

/-- `first c m com bm t` lists the words that the inner transcript absorbs before the cap of the slot oracle. In order, they are the first seven constants of `c.before` (the inner verifier's
key), the 27 words `words m`, the other constants, `com`, the bitmap `bm`, the count `t.s`, `c.pad - 20` zero words,
the digest words `t.clear` and the words `t.spare`. The 20 is the 27 message words less the 7 words of a message
digest. -/
noncomputable def first (c : Ran.Class) (m : List Octet) (com bm : List K) (t : Ran.Run) : List K :=
  (c.before.take 7).map Fields.word ++ words m ++ (c.before.drop 7).map Fields.word ++ com ++ bm ++
    [Fields.word t.s] ++ List.replicate (c.pad - 20) 0 ++ t.clear ++ t.spare

/-- The run `t` is a run of the inner verifier of size class `c` on the message `m`, the commitment `com` and the bitmap
`bm`, in the model `X` and under `salt`. The count `t.s` is below 2^(`c.pins.n` + 1), the lists `bm`, `com`,
`t.clear`, `t.spare` and `t.cap 1` have the lengths of the class, and `t.cap 0` is `com` without its first word. Each
opened row passes `Ran.Opens` against the cap of its tree. For all trees `e` that have the caps of `t` and hold the
opened rows, `innerQ` runs along the steps `ss` from the transcript started on `first` and `t.cap 1`, ends at `t.last`
and returns some `out`. If the five claims built from `t.left` hold for the extension of the entries `key`, then each
element of `out` holds on the data of the statement. -/
def Forces {R : Type} [Field R] [Algebra K R] (X : Model K R) (c : Ran.Class)
    (clearAt : ℕ → ℕ → Option ℕ) (ss : List (Step K)) (MU M Cz : ℕ) (key : List (Entry E4))
    (salt : ℕ → K) (m : List Octet) (com bm : List K) (t : Ran.Run) : Prop :=
  let h := c.head clearAt bm t.s t.clear
  t.s < 2 ^ (c.pins.n + 1) ∧ bm.length = 2 ^ c.pins.n / 64 ∧
  com.length = 1 + 7 * 2 ^ c.pins.capLog ∧ t.cap 0 = com.drop 1 ∧ t.clear.length = c.clear ∧
  t.spare.length = c.spare ∧ (∃ tr ∈ (sizes (h.on [] 0))[1]?, (t.cap 1).length = 7 * 2 ^ tr.1) ∧
  (∀ o ∈ t.opened, ∃ tr ∈ (sizes (h.on [] 0))[o.tree]?, Ran.Opens X c salt tr (t.cap o.tree) o) ∧
  let a := started X salt (Fields.word c.tag) (first c m com bm t) (t.cap 1)
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row), e.cap = t.cap →
      (∀ o ∈ t.opened, e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0) →
      ∃ out, RunsQ X e (innerQ wd e4 (OneMessageInner.wide h m 0)) ss a out t.last ∧
        ((∀ i < 5, ClaimFold.Holds (entrySum MU M key) (claim MU M Cz c.pins.n 0 t.left i)) →
          ∀ x ∈ out, x.Holds (OneMessageInner.wide h m 0).data)

/-- `System` holds a system of the outer proof: `pinned` has the fold's parameters, the table entries and the system's
key, `kind` is the size class of its inner proofs, and `levels` is the height of the tree of shards. `verify` is the
inner verifier in the circuit, which takes the message words, `com` and the bitmap words. `ran` maps a model, the
witness words, `com` and the verifier's output to the native run of the inner proof. -/
structure System (β : Type) where
  pinned : OneMessageFold.Pinned sorts E4
  kind : Shown.Kind
  levels : ℕ
  verify : (lanes com bm : List (Lc Q)) → M Q (Left Q β)
  ran : Model K Q → (ℕ → K) → (com : List (Lc Q)) → Left Q β → Ran.Run

/-- `atCom y` is the place of `com` in the first absorbed message of an inner transcript of size class `y`. It follows the
class's leading constants and the 27 message words. -/
def atCom (y : Shown.Kind) : ℕ := y.cls.before.length + 27
/-- `atS y` is the place of the word that holds `s` in the first absorbed message. It follows `com` and the bitmap words. -/
def atS (y : Shown.Kind) : ℕ := atCom y + y.coms + y.bms

/-- `Spells y st m` holds if the message `m` has at most 207 bytes. It also requires that the 27 words from offset 7 of
the first message of the start cell `st` equal `words m`. -/
def Spells (y : Shown.Kind) (st : Start sorts) (m : List Octet) : Prop :=
  m.length ≤ 207 ∧ cut (y.words 0 st.msg) 7 27 = words m

/-- `Admits y st` says that the start cell `st` fits the size class `y`. Its tag is the class's tag, the first seven
constants (the inner verifier's key) begin the words of its first message, and some message spells the next 27 words.
The class's other constants begin the words from word 34 on, the first message has `y.len` words, and the word at `atS
y` is below 2^(n + 1), where n is `y.cls.pins.n`. The words of the pad are not tested, so they need not be zero; in the run that `Forces` names they are zero. -/
def Admits (y : Shown.Kind) (st : Start sorts) : Prop :=
  let w := y.words 0 st.msg
  st.tag = Fields.word y.cls.tag ∧ (y.cls.before.take 7).map Fields.word <+: w ∧ (∃ m, Spells y st m) ∧
    (y.cls.before.drop 7).map Fields.word <+: w.drop 34 ∧ w.length = y.len ∧
    num (w.getD (atS y) 0) < 2 ^ (y.cls.pins.n + 1)

/-- `head y st` is the `Head` of an inner proof as `st`, the first hash input of its transcript, states it. It reads the
`y.bms` bitmap words after `com`, the number s at `atS y` and the `y.cls.clear` digest words from `y.atClear` on. It
passes them, with `y.clearAt`, to `y.cls.head`. -/
noncomputable def head (y : Shown.Kind) (st : Start sorts) : Head :=
  let w := y.words 0 st.msg
  y.cls.head y.clearAt (cut w (atCom y + y.coms) y.bms) (num (w.getD (atS y) 0))
    (cut w y.atClear y.cls.clear)
/-- `message y st` is a message that the start cell `st` spells, if one exists. Otherwise it is the empty message. -/
noncomputable def message (y : Shown.Kind) (st : Start sorts) : List Octet :=
  if h : ∃ m, Spells y st m then h.choose else []

variable {β : Type} (ys : List (System β))

/-- `kindOf ys st` is the first size class among the systems `ys` that admits the start cell `st`. It is none if no class
admits it. -/
noncomputable def kindOf (st : Start sorts) : Option Shown.Kind :=
  (ys.map System.kind).find? fun y => decide (Admits y st)

/-- `Opens ys m f` says that the first message `m` of a fold transcript opens the fold `f` (section 8 of specs/aggregate-proof-system.md). The fold's system
lies among `ys`, and the claims of `f` are spelled by limbs `ls`. In order of
absorption, `m` holds the count 5 k of claims with the system's key `f.name`, then the pieces of the claims, each
chunk filled to a call. -/
def Opens (m : sorts.Msg) (f : Fold sorts E4) : Prop :=
  f.toPinned ∈ ys.map System.pinned ∧ ∃ ls, Fold.Spelled limbs embAlg f.P f.v ls ∧
    m.1.reverse = (chunks 16 8 (Fields.word (5 * f.k) :: List.ofFn f.name) ++ Fold.pieces ls).map Shown.fill

/-- `foldReader ys` parses transcripts of the fold of claims under the tag 65534, for the pinned systems of `ys`. If some
fold satisfies `Opens` on a first message, it returns the count 5 k of claims and the `name` and `leaves` of one such
fold, and otherwise none. It reads a message as two elements of `E4`, from its first four words and from the rest, and
a draw as the element whose limbs are the first four output words. -/
noncomputable def foldReader : OneMessageFold.Reader sorts E4 where
  tag := Fields.word 65534
  systems := ys.map System.pinned
  opening m := if h : ∃ f, Opens ys m f then
    some ⟨5 * h.choose.k, h.choose.name, h.choose.leaves⟩ else none
  pair m := (Fold.el limbs embAlg (m.1.reverse.flatten.take 4),
    Fold.el limbs embAlg (m.1.reverse.flatten.drop 4))
  draw v := Fold.el limbs embAlg [v.2 0, v.2 1, v.2 2, v.2 3]

/-- `wordAt w i` is word `i` of the input `w` of one call of the inner hash. It is zero past the end of the input. -/
noncomputable def wordAt (w : sorts.Ws) (i : ℕ) : K := w.1.getD i 0

variable (d : Doms)

/-- `innerReader ys d` parses inner transcripts with the `head`, `message` and steps of the size class that `kindOf`
finds, and it reads no head and no caps if no size class admits the first hash input of the transcript. Its labels
name the rows and nodes of the key table's tree and of the inner proof's trees, from the tag and domains in `d`. Round
0 gives the digests of `com` after its first word and the cap of the slot oracle, and a later round gives the cap that
the steps place in it, if any. -/
noncomputable def innerReader : OneMessageInner.Reader sorts (List (List K)) (Fin 224 → K) where
  head st := (kindOf ys st).map fun y => head y st
  msg st := (kindOf ys st).elim [] fun y => message y st
  labels := ⟨fun n => label d.tag (d.regLeaf n), fun n => label d.tag (d.regNode n),
    label d.tag d.leaf, label d.tag d.node⟩
  q st := (kindOf ys st).elim (.done none) fun y =>
    reread (readQ (innerQ wordAt e4 (OneMessageInner.wide (head y st) (message y st) 0)) y.steps y.len) y.cuts
  items m _ := m.1.reverse
  stream v := v.2
  caps st r m := (kindOf ys st).elim [] fun y =>
    let w := y.words r m
    if r = 0 then digests (cut w (atCom y + 1) (y.coms - 1)) ++
      (entries 1 (w.drop y.atCap)).map (digest · 0)
    else (((sites 0 y.len y.steps).find? fun x => x.2.1 = r).map fun x =>
      (entries x.1 (cut w x.2.2.1 x.2.2.2)).map (digest · 0)).getD []
  wd := wordAt
  e4 := e4
  fill := default
  zero := 0

/-- `game ys d` is the game of inner proofs. It runs the inner proof's game with the reader `innerReader ys d` and with
`base d`. -/
noncomputable def game : Game sorts := OneMessageInner.innerGame (innerReader ys d) (base d)

/-- The rows that `y.verify` records force a run of the inner verifier. The claim is a `Spec` for every function `u` in
place of the permutation, every assignment of words `σ` and all forms `lanes`, `com` and `bm`. For each message `m`
whose words are the values of `lanes`, there is an `L` whose claims 0 to 4 are the values of the claims that
`y.verify` returns. `Forces` then holds for the run that `y.ran` reads from `σ`, with `L` as its field `left` and the
salt taken from statement word 16 on. -/
def System.Forced (y : System β) : Prop :=
  let s := y.pinned
  ∀ u σ lanes com bm, Spec (Shown.unit u) σ (y.verify lanes com bm) fun o =>
    ∀ m, lanes.map (vk σ) = words m → ∃ L : InnerClaims E4,
      o.claims.map (fun x => (x.1.map (Walk.val embAlg σ), Walk.val embAlg σ x.2)) = (List.range 5).map (fun i =>
        let c := claim s.MU s.M s.Cz s.ln 0 L i; (List.ofFn c.1, c.2)) ∧
      Forces (Shown.unit u) y.kind.cls y.kind.clearAt y.kind.steps s.MU s.M s.Cz s.key
        (fun i => σ (stmt (16 + i))) m (com.map (vk σ)) (bm.map (vk σ))
        { y.ran (Shown.unit u) σ com o with left := L }

/-- The size class `y` passes the tests `y.Ok d`, has at least 7 constants in `before`, and has `pad` at least 20. Its
steps satisfy `FollowsQ` for the inner verifier `innerQ` on every bitmap, every count `s` below 2^(`y.cls.pins.n` +
1), all digest words, every message and every way `wd` to read rows as words. -/
def Fair (y : Shown.Kind) : Prop :=
  y.Ok d ∧ 7 ≤ y.cls.before.length ∧ 20 ≤ y.cls.pad ∧ ∀ bm s clear m, s < 2 ^ (y.cls.pins.n + 1) →
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K),
      FollowsQ (innerQ wd e4 (OneMessageInner.wide (y.cls.head y.clearAt bm s clear) m 0)) y.steps

/-- The tests on the list of systems `ys` and the hash domains `d`. `systems`: each system passes `pinned.Ok`, has
`pinned.Cz` + 24 at most 911 and `pinned.ln` equal to the `n` of its size class, has a `Fair` class and is `Forced`.
`keys`: two systems with the same `pinned.name`, the system's key in the statement, have the same pinned data.
`kinds`: two size classes of the list that admit one start of a transcript are equal. `doms`: the domain `d.msgList`
of message lists and the domains of rows and nodes of the oracles' and key tables' trees lie below 2^24, and each of
the latter differs from `d.msgList`. -/
structure Ok : Prop where
  systems : ∀ y ∈ ys, y.pinned.Ok ∧ y.pinned.Cz + 24 ≤ 911 ∧ y.pinned.ln = y.kind.cls.pins.n ∧
    Fair d y.kind ∧ y.Forced
  keys : ∀ y ∈ ys, ∀ y' ∈ ys, y.pinned.name = y'.pinned.name → y.pinned = y'.pinned
  kinds : ∀ y ∈ ys, ∀ y' ∈ ys, ∀ st, Admits y.kind st → Admits y'.kind st → y.kind = y'.kind
  doms : d.msgList < 2 ^ 24 ∧ ∀ x, (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
    x < 2 ^ 24 ∧ x ≠ d.msgList

end Aggregate.Iop.Fidelity.OneMessage
