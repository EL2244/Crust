import Aggregate.Circuit.Statement.Fidelity.FoldMeaning
import Aggregate.Circuit.Statement.Fidelity.OuterMeaning
import Aggregate.Circuit.Statement.Fidelity.Run
import Aggregate.Circuit.Statement.Fidelity.Runs
import Aggregate.Inner.Statement.Events
import Aggregate.Inner.Statement.RingPinned
import Aggregate.Inner.Statement.Unpack
/-! # Readers and records of the inner hash game for the outer circuit

This module instantiates the inner hash game for the form with the ring digest (section 1 of specs/two-layer-variants.md), with inputs as lists of words, the
readers of the inner verifier and of the fold of claims (section 8
of specs/aggregate-proof-system.md), and the rows of the outer circuit's recording for each system. Any function `u`
stands in the place of the permutation, and the database must agree with the model of `u` on the inputs of the named
path, inner proof and fold while it stays free elsewhere. So the definitions serve the real inner hash and a uniform
one on whole inputs alike. The module also defines what a program of the soundness game names, when the circuit's
words meet the recording, when the database records the calls of one inner proof and of the fold, and the tests `Ok`
that the list of systems
and the domains of the inner hash
must pass. -/
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.MessageClaim Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.Events
open Aggregate.Iop.Fields (K E4)

/-- The types of the inner hash game: a salt, a digest and a cv have 7, 7 and 8 words, a tag is a word, and a label is a
tag with a domain below 2^24. An input is a list of fewer than 2^24 words, and a round's message is a list of fewer
than 2^16 calls of 16 words each, newest first. A value is the next cv with 224 output words, and a text is a message
of at most 207 bytes. -/
abbrev sorts : Sorts :=
  { Salt := Fin 7 → K, Tag := K, Lab := K × Fin (2 ^ 24), Ws := {l : List K // l.length < 2 ^ 24}
    Msg := {r : List (List K) // r.length < 2 ^ 16 ∧ ∀ b ∈ r, b.length = 16}
    CV := Fin 8 → K, Dig := Fin 7 → K, Val := (Fin 8 → K) × (Fin 224 → K)
    Txt := {m : List Octet // m.length ≤ 207} }

instance : Inhabited sorts.Ws := ⟨⟨[], by simp⟩⟩

/-- The word list `l` as an input of the inner hash. A list of 2^24 words or more gives the empty input instead. -/
noncomputable def input (l : List K) : sorts.Ws := if h : l.length < 2 ^ 24 then ⟨l, h⟩ else default
/-- The label with tag `tag` as a word and domain `dom` reduced modulo 2^24. -/
noncomputable def label (tag dom : ℕ) : sorts.Lab := (Fields.word tag, Fin.ofNat _ dom)
/-- The salt `s` as a function on all places. Place `i` holds salt word `i` for `i` below 7, and zero elsewhere. -/
noncomputable def wide (s : sorts.Salt) (i : ℕ) : K := if h : i < 7 then s ⟨i, h⟩ else 0

/-- The block `b` filled with zero words to 16 words, as lanes 0 to 15 of a call of the permutation. -/
noncomputable def fill (b : List K) : List K := b ++ List.replicate (16 - b.length) 0

/-- The absorbed words of a round, recovered from its calls `u`, oldest first. The first entry `cut` of the list of counts
says how many words to keep from each call, and a call with no count is dropped. With an empty list of counts, it
joins the calls whole. -/
def unfill : List (List ℕ) → List (List K) → List K
  | [], u => u.flatten
  | cut :: _, u => (List.zipWith List.take cut u).flatten

/-- The check `q` on flat word lists, turned into a check on the calls of each round. Each parse reads the words through
`unfill` with the current entry of `cuts`. Each challenge moves on to the next entry, so each round is cut by its own
counts. -/
def reread {Y Row S : Type} : FlatQ (List K) Y Row S → List (List ℕ) → FlatQ (List (List K)) Y Row S
  | .done o, _ => .done o
  | .send M parse k, cuts => .send M (fun u => parse (unfill cuts u)) fun a => reread (k a) cuts
  | .commit i M parse k, cuts => .commit i M (fun u => parse (unfill cuts u)) fun a => reread (k a) cuts
  | .chal C μ take k, cuts => .chal C μ take fun c => reread (k c) cuts.tail
  | .read i t xs k, cuts => .read i t xs fun rows => reread (k rows) cuts

/-- The transcript machine `m` after a list of steps, run in the model `limbs` on words that are all zero. A `draw` or
`more` step in which a squeeze refuses leaves the machine as it was before that step. The result gives the count of
words in each call for a run of these steps from `m`. -/
noncomputable def dry : List (Step K) → Mach K → Mach K
  | [], m => m
  | .skip ops :: ss, m => dry ss (absorbs limbs ops m (List.replicate (lens ops) 0))
  | .msg ops _ :: ss, m => dry ss (absorbs limbs ops m (List.replicate (lens ops) 0))
  | .cap _ n :: ss, m => dry ss (m.digests limbs n (List.replicate (7 * n) 0))
  | .draw now _ _ :: ss, m => dry ss (((squeezes limbs now m).map Prod.snd).getD m)
  | .more n :: ss, m => dry ss (((m.squeeze limbs n).map Prod.snd).getD m)

/-- Digest number `e` of the word list `w`: the seven words from place 7 e on, with zero past the end. -/
noncomputable def digest (w : List K) (e : ℕ) : sorts.Dig := fun i => w.getD (7 * e + i) 0
/-- The whole digests of the word list `w`, in order. -/
noncomputable def digests (w : List K) : List sorts.Dig := (List.range (w.length / 7)).map (digest w)

/-- The word model of the inner hash with the permutation replaced by `u`. -/
noncomputable def unit (u : (ℕ → K) → ℕ → K) : Model K Q := { limbs with U := u }

/-- The database `D` holds a value for the input `c`, and the model `X` computes that value. For a hash input, the first
seven output words equal Hash(w, dom, tag) under the salt. For a transcript's first or later round, the value holds
the next cv and the output stream, from the initial state of the tag or from the cv `k`. -/
def Agrees (X : Model K Q) (D : DB (Cell sorts) sorts.Val) (c : Cell sorts) : Prop :=
  let round (cap : List K) (m : sorts.Msg) (v : sorts.Val) :=
    List.ofFn v.1 = enter X cap m.1 ∧ ∀ p, v.2 p = stream X cap m.1 p
  ∃ v, D c = some v ∧ match c with
    | .hash s l w => ∀ i : Fin 7, v.2 (Fin.castLE (by norm_num) i) = hashT X (wide s) l.2 l.1 w.1 i
    | .start st => round (ivFs X (wide st.salt) st.tag) st.msg v
    | .step k m => round (List.ofFn k) m v

/-- `Lists X s tag ch rs` holds if the transcript chain `ch` has the rounds `rs`, newest first, each given as its calls,
under the salt `s` and the tag `tag`. The constructor `first` holds a first round whose message is the calls `r`, each
filled with zeros to 16 words. The constructor `next` extends a chain by a round whose cv `k` is the one that the
model reaches after the older rounds, and whose message is the filled calls `r`. -/
inductive Lists (X : Model K Q) (s : sorts.Salt) (tag : K) : Chain sorts → List (List (List K)) → Prop
  | first (m r) : m.1 = r.map fill → Lists X s tag (.first ⟨s, tag, m⟩) [r]
  | next {ch older} (k m r) : Lists X s tag ch older →
      List.ofFn k = cv X (ivFs X (wide s) tag) older → m.1 = r.map fill →
      Lists X s tag (.next ch k m) (r :: older)

/-- A size class of the inner proof with its reading. The field `cls` holds the parameters of the size class, and
`clearAt` gives the index of the digest word, if any, that a word of a slot's plane block shows. The field `steps`
holds the schedule of the inner verifier's transcript after message 0, and `pre` the constants (nu, 3, par) that come before `com` in
a shard's descriptor. -/
structure Kind where
  cls : Ran.Class
  clearAt : ℕ → ℕ → Option ℕ
  steps : List (Step K)
  pre : List ℕ

/-- A system of the outer proof. The field `pinned` holds its pinned tables, parameters and key, `kind` the size class of
its inner proofs, and `levels` the height of the tree of shards. The field `verify` records the inner verifier in the
circuit on the words of `md`, `com` and the bitmap, and `ran` gives the run that a permutation and the circuit's words
assign to the verifier's result. -/
structure System (β : Type) where
  pinned : FoldGame.Pinned sorts E4
  kind : Kind
  levels : ℕ
  verify : (dg com bm : List (Lc Q)) → M Q (Left Q β)
  ran : Model K Q → (ℕ → K) → Left Q β → Ran.Run

variable {β : Type}

/-- The count of words of `com`: one word for `n_sh`, then 7 words for each digest of the cap. -/
def Kind.coms (y : Kind) : ℕ := 1 + 7 * 2 ^ y.cls.pins.capLog
/-- The count of words of the bitmap, 2^nu / 64. -/
def Kind.bms (y : Kind) : ℕ := 2 ^ y.cls.pins.n / 64
/-- The place of the word `s` in message 0, after the constant words, `com` and the bitmap. -/
def Kind.atS (y : Kind) : ℕ := y.cls.before.length + y.coms + y.bms
/-- The place of the first digest word in message 0. It follows `s`, the 7 words of `md` and the zero pad. -/
def Kind.atClear (y : Kind) : ℕ := y.atS + 8 + y.cls.pad
/-- The place of the cap of `O1` in message 0, after the digest words and the spare words. -/
def Kind.atCap (y : Kind) : ℕ := y.atClear + y.cls.clear + y.cls.spare

/-- The length of message 0, which ends with the cap of `O1` as 7 words for each of its digests. -/
noncomputable def Kind.len (y : Kind) : ℕ :=
  y.atCap + 7 * 2 ^ ((sizes ((y.cls.head y.clearAt [] 0 []).on [] 0)).getD 1 (0, [], 0)).1

/-- The counts of words that each call of each round takes, rounds and calls oldest first. A run of the steps on zero
words fixes them. -/
noncomputable def Kind.cuts (y : Kind) : List (List ℕ) :=
  (dry y.steps (started limbs 0 0 (List.replicate y.atCap 0)
    (List.replicate (y.len - y.atCap) 0))).ended.reverse.map fun r => r.reverse.map List.length
/-- The words that round `r` absorbs, read from the calls of the message `m` by the counts of that round. -/
noncomputable def Kind.words (y : Kind) (r : ℕ) (m : sorts.Msg) : List K :=
  unfill (y.cuts.drop r) m.1.reverse

/-- The `n` words of `w` from place `a` on. -/
def cut (w : List K) (a n : ℕ) : List K := (w.drop a).take n

/-- The start input `st` belongs to this size class. Its tag is the class's tag, and its message 0 begins with the class's
constant words and has length `len`. The word `s` in it is below 2^(nu + 1). The words of the pad are not tested, so they need not be zero; in the run that `Forces` names they are zero. -/
def Kind.Admits (y : Kind) (st : Start sorts) : Prop :=
  st.tag = Fields.word y.cls.tag ∧ y.cls.before.map Fields.word <+: y.words 0 st.msg ∧
    (y.words 0 st.msg).length = y.len ∧ num ((y.words 0 st.msg).getD y.atS 0) < 2 ^ (y.cls.pins.n + 1)

/-- The head of the start input `st`. It holds the class data with the bitmap, `s` and the digest words, read from their
places in message 0. -/
noncomputable def Kind.head (y : Kind) (st : Start sorts) : Head :=
  let w := y.words 0 st.msg
  y.cls.head y.clearAt (cut w (y.cls.before.length + y.coms) y.bms) (num (w.getD y.atS 0))
    (cut w y.atClear y.cls.clear)

variable (ys : List (System β))

/-- The first size class among the systems `ys` that admits the start input `st`, if any. -/
noncomputable def kindOf (st : Start sorts) : Option Kind :=
  (ys.map System.kind).find? fun y => decide (y.Admits st)

/-- The message `m` is message 0 of the fold `f` of claims. The fold's pinned system is one of `ys`, and it names `k`
message digests. Oldest first, the message's calls are the 16-word chunks of the word 6 k, the system's key and the
message digests, then the pieces that spell the claims' points and values, each filled with zeros. -/
def Opens (m : sorts.Msg) (f : FoldGame.Fold sorts E4) : Prop :=
  f.toPinned ∈ ys.map System.pinned ∧ f.dgs.length = f.k ∧
    ∃ ls, Fold.Spelled limbs embAlg f.P f.v ls ∧
      let kk := List.ofFn f.name ++ f.dgs.flatMap List.ofFn
      m.1.reverse = (chunks 16 (kk.length + 1) (Fields.word (6 * f.k) :: kk) ++ Fold.pieces ls).map fill

/-- The reader of the fold of claims, under the tag 65534. It parses message 0 by `Opens` and reads a pair of elements of
E4 from the first eight words of a later message. It reads a challenge from four stream words, and texts and words as
bytes and 64-bit words. -/
noncomputable def foldReader : FoldGame.Reader sorts E4 where
  tag := Fields.word 65534
  systems := ys.map System.pinned
  opening m := if h : ∃ f, Opens ys m f then
    some ⟨6 * h.choose.k, h.choose.name, h.choose.dgs, h.choose.inners⟩ else none
  pair m := (Fold.el limbs embAlg (m.1.reverse.flatten.take 4),
    Fold.el limbs embAlg (m.1.reverse.flatten.drop 4))
  draw v := Fold.el limbs embAlg [v.2 0, v.2 1, v.2 2, v.2 3]
  bytes t := t.1
  words w := w.1.map fun k => BitVec.ofNat 64 (num k)

/-- The numbers that all size classes share. The field `tag` is the tag of trees and of message digests, `leaf` and `node`
are the domains of the inner proof's rows and nodes, and `msgList` is the domain of message digests. The fields
`regLeaf` and `regNode` give the domains of a key table's rows and nodes for each nu. -/
structure Doms where
  (tag leaf node msgList : ℕ)
  (regLeaf regNode : ℕ → ℕ)

variable (d : Doms)

/-- The reader of inner proofs. It takes the head and `md` from message 0 of a start input, and the check from the inner
verifier's schedule through `reread`. The caps of round 0 are those of `com` and of `O1`, and a later round holds the
cap that the steps place in it. -/
noncomputable def innerReader : Reader sorts (List (List K)) (Fin 224 → K) where
  head st := (kindOf ys st).map fun y => y.head st
  dg st := (kindOf ys st).elim 0 fun y => digest (cut (y.words 0 st.msg) (y.atS + 1) 7) 0
  labels := ⟨fun n => label d.tag (d.regLeaf n), fun n => label d.tag (d.regNode n),
    label d.tag d.leaf, label d.tag d.node⟩
  q st ρ := (kindOf ys st).elim (.done none) fun y => reread (readQ (innerQ
    (wordOfCell (foldReader ys)) e4 ((y.head st).on (ρ.map Subtype.val) 0)) y.steps y.len) y.cuts
  items m _ := m.1.reverse
  stream v := v.2
  caps st r m := (kindOf ys st).elim [] fun y =>
    let w := y.words r m
    if r = 0 then digests (cut w (y.cls.before.length + 1) (y.coms - 1)) ++
      (entries 1 (w.drop y.atCap)).map (digest · 0)
    else (((sites 0 y.len y.steps).find? fun x => x.2.1 = r).map fun x =>
      (entries x.1 (cut w x.2.2.1 x.2.2.2)).map (digest · 0)).getD []
  e4 := e4
  fill := default

/-- The shared fields of the game: a value's digest is its first seven output words, its cv is its first part, an input's
length is its count of words, and a node's children are at most the first four whole digests of its input. A message
list's input, under the label of message digests, is its code as words, or the empty list if the code has 2^24 words
or more. The other fields hold placeholders that `innerGame` and `FoldGame.foldGame` fill. -/
noncomputable def base : Game sorts where
  dig v i := v.2 (Fin.castLE (by norm_num) i)
  cv v := v.1
  len w := w.1.length
  msgLab := label d.tag d.msgList
  code ρ := input ((code (ρ.map Subtype.val)).map fun w => Fields.word w.toNat)
  kids w := (digests w.1).take 4
  inner _ := False
  weight _ := 0
  room _ := 0
  msgPtrs _ := []
  shape _ _ := none
  caps _ := []
  isCom _ _ := False
  derived _ _ := False
  runs _ := False
  before _ := False
  after _ _ := False
  ext _ := False
  line _ := 0
  accepts _ _ _ := False
  holds _ _ _ := False

/-- The game on the inner hash for inner proofs of the systems `ys` under the tag and domains `d`. It is `innerGame`
applied to the reader of inner proofs, the reader of folds and `base d`. -/
noncomputable def game : Game sorts := innerGame (innerReader ys d) (foldReader ys) (base d)

/-- The tree of shards. A commitment is an input, its descriptor has tag 0 and domain 0x1d, and a node has tag 0 and
domain 0x1e. A node's input joins its two children's digests, and zero stands for a shard with no key. -/
noncomputable def index : Index sorts where
  Com := sorts.Ws
  shard := label 0 0x1d
  index := label 0 0x1e
  desc := id
  node a b := ⟨List.ofFn a ++ List.ofFn b, by simp⟩
  zero := 0

/-- The sizes of the outer circuit for the system: the height of the tree of shards, the bitmap words, `k`, the words of
`com`, the end 36 + 4 NV of the accumulator in the statement, and the descriptor's constant words. -/
def System.dims (y : System β) : Dims :=
  ⟨y.levels, y.kind.bms, y.pinned.k, y.kind.coms, 36 + 4 * (y.pinned.MU + y.pinned.M + 6), y.kind.pre⟩
/-- The stack of tables of the system, with `MU` column bits, `M` row bits (MR in the specification) and 4 bits for the
table number. -/
def System.stack (y : System β) : Stack := ⟨y.pinned.MU, y.pinned.M, 4⟩
/-- The whole recording of the outer circuit for the system. For each inner proof it hashes the shard's descriptor and its
path in the tree of shards and runs the inner verifier `verify`. It also runs the fold of claims. -/
def System.whole (y : System β) :=
  outerRows ops y.dims y.stack (fun _ => y.verify) (Fold.fold ops y.stack y.pinned.Cz) {}

/-- What a program of the soundness game names: a registration call `call`, a system `y`, and for each inner proof its
shard `shard`, bitmap `bm`, message list `msgList` and message digest `dg`. The field `root` holds the top of the tree
of shards, `u` any function in the place of the permutation, `σ` the circuit's words, and `c` the number of the inner
proof in question. The fields `inner` and `fold` hold the transcript chains of that inner proof and of the fold, `reg`
the shard's keys and matrices, `rows` the rows of its key table, and `trapdoor` a trapdoor. -/
structure Play (β : Type) where
  call : Call index
  y : System β
  shard : ℕ → ℕ
  bm : ℕ → List K
  msgList : ℕ → List sorts.Txt
  dg : ℕ → sorts.Dig
  root : sorts.Dig
  u : (ℕ → K) → ℕ → K
  σ : ℕ → K
  c : ℕ
  (inner fold : Chain sorts)
  reg : Decode.Shard
  rows : ℕ → ℕ → ℕ → ℕ → ℤ
  trapdoor : Decode.Trapdoor

variable (eA : List Octet → Fin 6 → Fin 5 → Circuit.Ring.V) (D : DB (Cell sorts) sorts.Val)
  (p : Play β)

/-- The statement of inner proof `p.c`: its size class, the bitmap `p.bm p.c`, the messages of its message list and the
key table's rows `p.rows`. The count `s` of used slots and the digest words come from the run that the words `p.σ`
give the recorded inner verifier. They are 0 and the empty list if the recording has no inner proof `p.c`. -/
noncomputable def Play.digested : Statement :=
  let t := (p.y.whole.1.1[p.c]?).map fun l => p.y.ran (unit p.u) p.σ l.left
  (p.y.kind.cls.head p.y.kind.clearAt (p.bm p.c) (t.elim 0 (·.s)) (t.elim [] (·.clear))).on
    ((p.msgList p.c).map Subtype.val) p.rows

/-- The rules that a play meets, where `p.call` is a call of Register and `k` and `ln` are fields of `p.y.pinned`.
`system` puts the system in `ys`, equates its `levels` with the height `p.call.depth` of the tree of shards, and puts
`p.c` below `k`; `root` says that `D` gives `p.root` as the root of that tree. `entries` says that each of the `k`
entries names a shard below 2^depth that has a commitment, has m set offsets with 1 ≤ m ≤ 2^ln - 16, lists m messages,
and has `p.dg c` as the digest that `D` gives the code of these messages under the call's salt. `reg` applies if the
size class admits the first hash input `p.inner.start` and the words that the call hashes to the descriptor of shard
`p.shard p.c` are `pre` followed by the `com` in that input; then `Hashed` holds for the call's word of that shard at
the places of `com`, and that word is the committed key table with rows `p.rows` (`IsC0`). `derived` says that the key
table in `p.digested` is derived from the shard's keys and matrices `p.reg`, with `eA` as the expansion of ML-DSA's
matrix A. -/
structure Ruled : Prop where
  system : p.y ∈ ys ∧ p.y.levels = p.call.depth ∧ p.c < p.y.pinned.k
  entries : ∀ c < p.y.pinned.k, let m := #(p.y.kind.cls.indices (p.bm c))
    p.shard c < 2 ^ p.call.depth ∧ p.call.com (p.shard c) ≠ none ∧ 1 ≤ m ∧
    m ≤ 2 ^ p.y.pinned.ln - 16 ∧ (p.msgList c).length = m ∧
    digOf (game ys d) D p.call.salt (base d).msgLab ((base d).code (p.msgList c)) = some (p.dg c)
  root : regDig (game ys d) D p.call p.call.depth 0 = some p.root
  reg : p.y.kind.Admits p.inner.start → p.call.com (p.shard p.c) = some (input (p.y.kind.pre.map Fields.word ++
      cut (p.y.kind.words 0 p.inner.start.msg) p.y.kind.cls.before.length p.y.kind.coms)) →
    let w := p.call.word (p.shard p.c)
    (Hashed (game ys d) D (.first p.inner.start) fun x =>
      if (game ys d).isCom p.inner.start x then some (w x) else none) ∧
    IsC0 (wordOfCell (foldReader ys)) ((p.y.kind.head p.inner.start).on [] p.rows)
      ((reading (innerReader ys d) (foldReader ys)).rows p.inner.start (fun x => {w x}) 0)
  derived : Decode.Derived eA p.reg p.digested.l

/-- The circuit's words `σ` satisfy each row, call and AND instance of the recording under the permutation `u`. Statement
words 2 to 8 hold the system's key, words 9 to 15 hold `top`, and words 16 to 22 hold the salt. For each inner proof,
the statement holds the binary digits of its shard, its bitmap and its message digest. -/
structure Meets : Prop where
  good : Good (unit p.u) p.σ p.y.whole.2
  key : said p.σ 2 7 = List.ofFn p.y.pinned.name
  root : said p.σ 9 7 = List.ofFn p.root
  salt : said p.σ 16 7 = List.ofFn p.call.salt
  payload : ∀ c < p.y.pinned.k,
    digitsOf p.σ p.y.dims c = (List.range p.y.levels).map (fun l =>
      if (p.shard c).testBit l then 1 else 0) ∧
    bitsOf p.σ p.y.dims c = p.bm c ∧ digestOf p.σ p.y.dims c = List.ofFn (p.dg c)

/-- The database `D` agrees with the model of `u` on the descriptor and nodes of inner proof `c`'s path to `top` and on
each opened row and node, as the words `σ` hold them, each a list of fewer than 2^24 words. The chain `inner` lists
the rounds of that inner verifier's transcript under the salt and the size class's tag, and the chain `fold` lists
those of the fold under the tag 65534. `D` also agrees on the last input of each prefix of both chains. -/
def Recorded : Prop :=
  let X := unit p.u
  let hash (tag dom : ℕ) (w : List K) :=
    w.length < 2 ^ 24 ∧ Agrees X D (.hash p.call.salt (label tag dom) (input w))
  ∃ l ∈ p.y.whole.1.1[p.c]?, hash 0 0x1d (l.hashed.map (vk p.σ)) ∧
    (∀ w ∈ l.kids, hash 0 0x1e (w.map (vk p.σ))) ∧
    (let t := p.y.ran X p.σ l.left;
      Lists X p.call.salt (Fields.word p.y.kind.cls.tag) p.inner t.last.ended ∧ ∀ o ∈ t.opened,
        hash d.tag (p.y.kind.cls.doms o.tree).1 o.row ∧
        ∀ w ∈ o.kids, hash d.tag (p.y.kind.cls.doms o.tree).2 w) ∧
    Lists X p.call.salt (Fields.word 65534) p.fold (view X p.σ p.y.whole.1.2).ended ∧
    ∀ ch ∈ p.inner.prefixes ++ p.fold.prefixes, Agrees X D ch.last

/-- The recording of `y.verify` forces a run of the inner verifier. The claim covers every function `u` in the place of
the permutation, all inputs `dg`, `com` and `bm`, and all words `σ` that meet what `y.verify` records, the calls of
the permutation under `u` included (`Spec`). It assumes that the message digest `dg` has seven entries and that each
entry of the three inputs is a word under `σ`. Then for some `L` the output claims are the five claims of `L` on fixed
tables as proof number 0, the slot point and the row point are the first `ln` coordinates of `L.zo` and the first 20
of `L.zc`, and the value for the message table is `L.Mv`. Also `Forces` holds for the run `y.ran` with `L` in its
field `left`, on the values of the three inputs and under the salt in the statement words from 16 on. -/
def System.Forced (y : System β) : Prop :=
  let s := y.pinned
  ∀ u σ dg com bm, Spec (unit u) σ (y.verify dg com bm) fun o =>
    dg.length = 7 → (∀ a ∈ dg ++ com ++ bm, IsWord σ a) → ∃ L : InnerClaims E4,
      o.claims.map (fun x => (x.1.map (Walk.val embAlg σ), Walk.val embAlg σ x.2)) = (List.range 5).map (fun i =>
        let c := claim s.MU s.M s.Cz s.ln 0 L i; (List.ofFn c.1, c.2)) ∧
      o.slot.map (Walk.val embAlg σ) = (List.range s.ln).map L.zo ∧
      o.row.map (Walk.val embAlg σ) = (List.range 20).map L.zc ∧ Walk.val embAlg σ o.value = L.Mv ∧
      Forces (unit u) y.kind.cls y.kind.clearAt y.kind.steps s.MU s.M s.Cz s.key
        (fun i => σ (stmt (16 + i))) (com.map (vk σ)) (bm.map (vk σ)) (dg.map (vk σ))
        { y.ran (unit u) σ o with left := L }

/-- This states that the size class `y.cls` is one of the pinned classes, that every element of `c.ids₁` lies below
2^`c.pins.g₀.kappa`, and that its tag is below 2^16 and differs from the fold's tag 65534, with the tree tag and the
domains of rows, nodes and key tables that `d` fixes. Its steps are sound for the length `y.len`, and `(lead
y.steps).1` is 0. For every bitmap, every count `s` below 2^(n + 1), all digest words and all message lists, the steps
have the inner verifier's rounds, place each later Merkle cap in the round of its tree, and follow the inner
verifier's checks. -/
def Kind.Ok (y : Kind) : Prop :=
  let c := y.cls
  (c.pins, c.tabs) ∈ pinnedClasses ∧ c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) ∧
  c.tag < 2 ^ 16 ∧ c.tag ≠ 65534 ∧ c.treeTag = d.tag ∧ c.leaf = d.leaf ∧ c.node = d.node ∧
  c.regLeaf = d.regLeaf c.pins.n ∧ c.regNode = d.regNode c.pins.n ∧ Sound y.len y.steps ∧
  (lead y.steps).1 = 0 ∧ ∀ bm s clear ρ, s < 2 ^ (c.pins.n + 1) →
    let Z := (c.head y.clearAt bm s clear).on ρ 0
    Walk.rounds y.steps = innerRounds Z ∧
    (∀ b : Labels sorts, (sites 0 y.len y.steps).map (fun x => (x.1, x.2.1)) =
      ((trees b Z).zipIdx.drop 2).map fun t => (t.2, t.1.round)) ∧
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K), FollowsQ (innerQ wd e4 Z) y.steps

/-- The tests on the list of systems `ys` and the domains `d`. `systems` asks of each system that its pinned data pass
their test, that `Cz` + 24 ≤ 911, that `ln` is the `n` of its size class, and that `Kind.Ok` and `System.Forced` hold.
`keys` says that two systems with one key `name` have the same pinned data, and `kinds` says that two systems whose
size classes admit one first hash input of a transcript have the same `kind`. `doms` puts the message digest's domain
and each domain of rows or nodes, of an inner proof's trees or of a key table's tree, below 2^24, and keeps the latter
domains apart from the former. -/
structure Ok : Prop where
  systems : ∀ y ∈ ys, y.pinned.Ok ∧ y.pinned.Cz + 24 ≤ 911 ∧ y.pinned.ln = y.kind.cls.pins.n ∧
    y.kind.Ok d ∧ y.Forced
  keys : ∀ y ∈ ys, ∀ y' ∈ ys, y.pinned.name = y'.pinned.name → y.pinned = y'.pinned
  kinds : ∀ y ∈ ys, ∀ y' ∈ ys, ∀ st, y.kind.Admits st → y'.kind.Admits st → y.kind = y'.kind
  doms : d.msgList < 2 ^ 24 ∧ ∀ x, (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
    x < 2 ^ 24 ∧ x ≠ d.msgList

end Aggregate.Iop.Fidelity.Shown
