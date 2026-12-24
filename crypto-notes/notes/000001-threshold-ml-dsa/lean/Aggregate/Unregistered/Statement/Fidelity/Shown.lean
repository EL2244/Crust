import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Unregistered.Statement.Fidelity.OuterDefs
import Aggregate.Unregistered.Statement.Fidelity.Ran
/-! # Fidelity of the outer circuit for unregistered keys

This module ties the rows of the outer circuit to the hash games of the inner proof and of the fold, for the form with
unregistered keys (sections 3, 5 and 6 of specs/unregistered-keys.md). A cell is one input of the hash and holds words, the
readers follow the verifier's own schedule, and an arbitrary function replaces the permutation. A run uses three
salts: that of the pair table, that of an inner proof's list and that of the fold, so a cell holds its salt as part of
its input. `ThreeStmt` claims that, for tested systems and a record of the hash that holds the calls of the run, words
which meet the rows give a clash, a false claim in the fold, or an accepted inner proof. `BoundStmt` claims a bound on
the chance of the bad event of these games. -/
open Aggregate.Circuit Aggregate.Circuit.Unregistered Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame.Any Compressed

open Classical Finset
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.Fidelity.Shown.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Ran (num e4 entries started)
open Aggregate.Iop.Fidelity.Ran.Any (sizes Forces)
open Aggregate.Iop.InnerGame (Labels)
open Aggregate.Iop.InnerGame.Any (Head Reader IsC0 trees reading wordOfCell)
open Aggregate.Iop.FoldGame.Any (caps foldGame muWords rowsOf Tested)
open Aggregate.Iop.Events (Hashed digOf)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

/-- A salt of the inner hash: seven words of `K`. -/
abbrev Salt : Type := Fin 7 → K

/-- The types of the game are those of `Shown.sorts`, but the game's own salt type is trivial and the salt moves into the
data. An input of the hash is a salt, its words and a list of at most 1008 salts, and the message of a round is a salt
with its calls. The text of an entry is a salt, the seven-word digest of a key and the 64 bytes of mu. -/
abbrev sorts : Sorts :=
  { Shown.sorts with
    Salt := Unit
    Ws := Salt × Shown.sorts.Ws × {l : List Salt // l.length ≤ 1008}
    Msg := Salt × Shown.sorts.Msg
    Txt := Salt × (Fin 7 → K) × {m : List Octet // m.length = 64} }

/-- `salted s w` is the input of the hash with words `w` under the salt `s`, with an empty list of further salts. `cell s
tag dom w` is the cell of that input under the label of `tag` and `dom`. -/
noncomputable def salted (s : Salt) (w : List K) : sorts.Ws := (s, input w, ⟨[], Nat.zero_le _⟩)
@[inherit_doc salted] noncomputable def cell (s : Salt) (tag dom : ℕ) (w : List K) : Cell sorts :=
  .hash () (label tag dom) (salted s w)

noncomputable instance : Inhabited sorts.Ws := ⟨salted 0 []⟩

/-- Word `i` of the inner hash of `ws` under the salt `s`, the domain `dom` and the tag `tag`, computed with the
permutation of `X`. At the domain 0x2a, that of a list's digest, it is the counted hash: the count of words comes
first and the initial state has length 0. At any other domain it is `hashT`. -/
noncomputable def hashA (X : Model K Q) (s : Salt) (dom : ℕ) (tag : K) (ws : List K) (i : ℕ) : K :=
  if dom = 0x2a then chain X (ws.length / 16) (X.wd ws.length :: ws) (fun l => if l < 6 then wide s l else
    if l = 6 then tag + X.wd (dom * 2 ^ 16) else wide s 6) (49 + i)
  else hashT X (wide s) dom tag ws i

/-- `D` records a value at the cell `c`, and it is the value that the permutation of `X` gives. For a hash cell, the first
seven words of the value's second part are the digest `hashA` under the input's own salt. For a round, the first part
is `enter` and the second part is `stream` of the message, taken from the initial state of the salt and tag at a start
cell and from the chaining value `k` at a later cell. -/
def Agrees (X : Model K Q) (D : DB (Cell sorts) sorts.Val) (c : Cell sorts) : Prop :=
  let round (cap : List K) (m : Shown.sorts.Msg) (v : sorts.Val) :=
    List.ofFn v.1 = enter X cap m.1 ∧ ∀ p, v.2 p = stream X cap m.1 p
  ∃ v, D c = some v ∧ match c with
    | .hash _ l w => ∀ i : Fin 7, v.2 (Fin.castLE (by norm_num) i) = hashA X w.1 l.2 l.1 w.2.1.1 i
    | .start st => round (ivFs X (wide st.msg.1) st.tag) st.msg.2 v
    | .step k m => round (List.ofFn k) m.2 v

/-- The chain has the listed rounds, newest first, under the salt `s` and the tag `tag`. `first` is a start cell with this
tag and salt, whose message is the calls of `r` padded by `fill`. `next` adds such a message with the salt 0, at the
chaining value that the older rounds give. -/
inductive Lists (X : Model K Q) (s : Salt) (tag : K) : Chain sorts → List (List (List K)) → Prop
  | first (m r) : m.1 = r.map fill → Lists X s tag (.first ⟨(), tag, s, m⟩) [r]
  | next {ch older} (k m r) : Lists X s tag ch older →
      List.ofFn k = cv X (ivFs X (wide s) tag) older → m.1 = r.map fill →
      Lists X s tag (.next ch k (0, m)) (r :: older)

/-- A size class of inner proofs. `cls` holds the constants of the class, `clearAt` the data that places the clear items,
and `steps` the schedule by which the verifier reads and draws. `pre` holds the constants that stand before the
commitment in the descriptor of the pair table. -/
structure Kind where
  cls : Ran.Any.Class
  clearAt : ℕ → ℕ → Option ℕ
  steps : List (Step K)
  pre : List ℕ

/-- A system of the outer proof: `pinned` holds its fixed parameters, key and tables, and `kind` is the size class of its
inner proofs. `verify` records the rows of the inner verifier from the table's salt, the list's salt, the list's
digest, the commitment and the count s of used slots. `ran` is the native run that a model of the permutation and an
assignment of words give to the result of `verify`. -/
structure System (β : Type) where
  pinned : FoldGame.Pinned sorts E4
  kind : Kind
  verify : (ts : List ℕ) → (own dg com : List (Lc Q)) → Lc Q → M Q (Left Q β)
  ran : Model K Q → (ℕ → K) → Left Q β → Ran.Any.Run

variable {β : Type}

/-- The number of words in the commitment to the pair table: one word, then seven for each digest of the cap. -/
def Kind.coms (y : Kind) : ℕ := 1 + 7 * 2 ^ y.cls.pins.capLog
/-- The place of the count s of used slots in message 0. It follows the constants of the class and the commitment. -/
def Kind.atS (y : Kind) : ℕ := y.cls.before.length + y.coms
/-- The place of the first digest word in message 0. It follows s, the seven words of the list's digest and the pad. -/
def Kind.atClear (y : Kind) : ℕ := y.atS + 8 + y.cls.pad
/-- The place of the cap of the slot oracle O1 in message 0. It follows the digest words and `y.cls.spare` further words. -/
def Kind.atCap (y : Kind) : ℕ := y.atClear + y.cls.clear + y.cls.spare

/-- The number of words in message 0, which ends with the cap of the slot oracle O1. The cap has seven words a digest, and
its size comes from entry 1 of `sizes`. -/
noncomputable def Kind.len (y : Kind) : ℕ :=
  y.atCap + 7 * 2 ^ ((sizes (y.cls.head y.clearAt 0 []).blank).getD 1 (0, [], 0)).1

/-- For each round, oldest first, the number of words in each of its calls. A dry run of the steps, started on a message 0
of zero words, gives these numbers. -/
noncomputable def Kind.cuts (y : Kind) : List (List ℕ) :=
  (dry y.steps (started limbs 0 0 (List.replicate y.atCap 0)
    (List.replicate (y.len - y.atCap) 0))).ended.reverse.map fun r => r.reverse.map List.length
/-- The words of `m`, read as the message of round `r`. The counts of `y.cuts` from round `r` on remove the padding of its
calls. -/
noncomputable def Kind.words (y : Kind) (r : ℕ) (m : sorts.Msg) : List K :=
  unfill (y.cuts.drop r) m.2.1.reverse

/-- The start cell `st` belongs to this size class: it has the tag of the class, and its message 0 begins with the
constants of the class and has `y.len` words. The count s that it holds satisfies 16 < s <= 2^n, as the start in
section 5 of specs/unregistered-keys.md requires. The words of the pad are not tested, so they need not be zero; in the run that `Ran.Any.Forces` names they are zero. -/
def Kind.Admits (y : Kind) (st : Start sorts) : Prop :=
  st.tag = Fields.word y.cls.tag ∧ y.cls.before.map Fields.word <+: y.words 0 st.msg ∧
    (y.words 0 st.msg).length = y.len ∧ 16 < num ((y.words 0 st.msg).getD y.atS 0) ∧
    num ((y.words 0 st.msg).getD y.atS 0) ≤ 2 ^ y.cls.pins.n

/-- The head of an inner proof, built from the size class, the count s and the digest words that message 0 of `st` holds. -/
noncomputable def Kind.head (y : Kind) (st : Start sorts) : Head :=
  let w := y.words 0 st.msg
  y.cls.head y.clearAt (num (w.getD y.atS 0)) (cut w y.atClear y.cls.clear)

variable (ys : List (System β))

/-- The first size class among the systems `ys` that admits the start cell `st`, or none. -/
noncomputable def kindOf (st : Start sorts) : Option Kind :=
  (ys.map System.kind).find? fun y => decide (y.Admits st)

/-- `m` is message 0 of the fold `f`, whose system is among `ys`. Its calls are, padded by `fill`, the count 6 k of claims
with the system's key, then the words that spell the points and values of the claims. This is the start of the fold of
section 8 of specs/aggregate-proof-system.md, with no message digests. -/
def Opens (m : sorts.Msg) (f : FoldGame.Any.Fold sorts E4) : Prop :=
  f.toPinned ∈ ys.map System.pinned ∧ ∃ ls, Fold.Spelled limbs embAlg f.P f.v ls ∧
    m.2.1.reverse = (chunks 16 8 (Fields.word (6 * f.k) :: List.ofFn f.name) ++ Fold.pieces ls).map fill

/-- A word of `K` as a string of 64 bits. -/
noncomputable def wordBits (k : K) : BitVec 64 := BitVec.ofNat 64 (num k)

/-- A key of 1,952 bytes whose words, in the sense of section 3 of specs/unregistered-keys.md, are `w`. It is
the empty string if no such key exists. -/
noncomputable def keyOf (w : List K) : List Octet :=
  if h : ∃ pk, pk.length = 1952 ∧ keyWords pk = w.map wordBits then h.choose else []

/-- The reader of the fold's transcript, under the tag 65534, for the systems `ys`. It reads message 0 by `Opens`, a later
message as two elements of `E4` (the first four words and the rest), and a draw as the first four words of the stream.
It also fixes `X` as the generator of `K` inside `E4`, and reads keys, mu, digests and words as bytes or bits. -/
noncomputable def foldReader : FoldGame.Any.Reader sorts E4 where
  tag := Fields.word 65534
  systems := ys.map System.pinned
  opening m := if h : ∃ f, Opens ys m f then
    some ⟨6 * h.choose.k, h.choose.name, h.choose.leaves⟩ else none
  pair m := (Fold.el limbs embAlg (m.2.1.reverse.flatten.take 4),
    Fold.el limbs embAlg (m.2.1.reverse.flatten.drop 4))
  draw v := Fold.el limbs embAlg [v.2 0, v.2 1, v.2 2, v.2 3]
  X := algebraMap K E4 xK
  key w := keyOf w.2.1.1
  mu t := t.2.2.1
  dig v := List.ofFn fun i => wordBits (v i)
  words w := w.2.1.1.map wordBits

/-- The numbers that all size classes share. `tag` is the tag of trees, lists and keys, `leaf` and `node` are the domains
of the rows and nodes of an inner proof's trees, `msgList` is the domain of a list's digest and `key` that of a key's
digest. `regLeaf n` and `regNode n` are the domains of the rows and nodes of the pair table for 2^n slots. -/
structure Doms where
  (tag leaf node msgList key : ℕ)
  (regLeaf regNode : ℕ → ℕ)

variable (d : Doms)

/-- The reader of inner proofs, which takes the size class of a start cell from `kindOf`. It reads the head, the list's
digest as the seven words after s, and runs `innerQ` along the steps and cuts of the class. Round 0 holds the cap of
the pair table and then the cap of O1, and a later round holds the cap that the steps place in it, if any. -/
noncomputable def innerReader : Reader sorts (List (List K)) (Fin 224 → K) where
  head st := (kindOf ys st).map fun y => y.head st
  dg st := (kindOf ys st).elim 0 fun y => digest (cut (y.words 0 st.msg) (y.atS + 1) 7) 0
  labels := ⟨fun n => label d.tag (d.regLeaf n), fun n => label d.tag (d.regNode n),
    label d.tag d.leaf, label d.tag d.node⟩
  q st ρ := (kindOf ys st).elim (.done none) fun y => reread (readQ (innerQ
    (wordOfCell (foldReader ys)) e4 ((y.head st).on ((foldReader ys).pairs ρ) 0 0)) y.steps y.len) y.cuts
  items m _ := m.2.1.reverse
  stream v := v.2
  caps st r m := (kindOf ys st).elim [] fun y =>
    let w := y.words r m
    if r = 0 then digests (cut w (y.cls.before.length + 1) (y.coms - 1)) ++
      (entries 1 (w.drop y.atCap)).map (digest · 0)
    else (((sites 0 y.len y.steps).find? fun x => x.2.1 = r).map fun x =>
      (entries x.1 (cut w x.2.2.1 x.2.2.2)).map (digest · 0)).getD []
  e4 := e4
  fill := default

/-- The part of the game that reads values, lengths, codes and nodes: a digest is the first seven words of a value's
second part, and a node has as children the first four digests of its input at most. The code of a list is the key
digest and mu of each entry in order, under the first entry's salt, and it also carries the first 1008 salts if the
salts are not all equal. The fields from `inner` on are placeholders for `innerGame` and `foldGame` to fill. -/
noncomputable def frame : Game sorts where
  dig v i := v.2 (Fin.castLE (by norm_num) i)
  cv v := v.1
  len w := w.2.1.1.length
  msgLab := label d.tag d.msgList
  code ρ := let s := (ρ.map Prod.fst).headD 0
    (s, input (ρ.flatMap fun t => List.ofFn t.2.1 ++ (muWords t.2.2.1).map fun w => Fields.word w.toNat),
      ⟨if ∀ t ∈ ρ, t.1 = s then [] else (ρ.map Prod.fst).take 1008, by split_ifs <;> simp⟩)
  kids w := (digests w.2.1.1).take 4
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

/-- `frame d` with keys added: the label of a key's digest, the test that an input has the 244 words of a key, and the key
digest that an entry holds. The remaining predicates are false placeholders. -/
noncomputable def base : GameK sorts where
  frame := frame d
  keyLab := label d.tag d.key
  isKey w := w.2.1.1.length = 244
  kd t := t.2.1
  before _ := False
  after _ _ := False
  ext _ := False
  accepts _ _ _ := False
  holds _ _ _ := False

/-- The game of the inner proofs, built by `innerGame` from the two readers and `base d`. -/
noncomputable def game : GameK sorts := innerGame (innerReader ys d) (foldReader ys) (base d)

/-- The numbers of the outer circuit: two zeros, the count k of inner proofs, the length of the commitment, the place 36 +
4 NV where the accumulator ends in the statement, and the constants of the descriptor. Here NV = MU + M + 6 is the
number of coordinates of a point. -/
def System.dims (y : System β) : Dims :=
  ⟨0, 0, y.pinned.k, y.kind.coms, 36 + 4 * (y.pinned.MU + y.pinned.M + 6), y.kind.pre⟩
/-- The shape of the system's stack of tables: `MU` column bits, `M` row bits and 4 table bits. -/
def System.stack (y : System β) : Stack := ⟨y.pinned.MU, y.pinned.M, 4⟩
/-- The recording of the whole outer circuit of `y` at the salt `ts` of the pair table, started from the empty recording.
It uses `y.verify ts` for each inner proof and the system's fold of claims. -/
def System.whole (y : System β) (ts : List ℕ) :=
  Any.outerRows ops ts y.dims (fun _ => y.verify ts) (Fold.fold ops y.stack y.pinned.Cz) {}

/-- The salt whose seven words are the first seven numbers of `ts`. A missing number counts as 0. -/
noncomputable def saltOf (ts : List ℕ) : Salt := fun i => Fields.word (ts.getD i 0)

/-- The data of a run: `ts` is the salt of the pair table, `y` the system, `com` the table's descriptor, `root` its
digest, `word` the inputs at the positions under the commitment, and `a`, `b` the coefficients of the pairs. `list`,
`salt` and `dg` give each inner proof its list, salt and digest, and `foldSalt` is the salt of the fold. `u` stands
for the permutation, `σ` gives the circuit's words, `c` names one inner proof, and `inner` and `fold` are the chains
of that proof and of the fold. -/
structure Play (β : Type) where
  ts : List ℕ
  y : System β
  com : List K
  root : sorts.Dig
  word : Pos → sorts.Ws
  (a b : ℕ → ℕ → ℤ)
  list : ℕ → List (KDefine.Entry sorts)
  salt : ℕ → Salt
  dg : ℕ → sorts.Dig
  foldSalt : Salt
  u : (ℕ → K) → ℕ → K
  σ : ℕ → K
  c : ℕ
  (inner fold : Chain sorts)

variable (D : DB (Cell sorts) sorts.Val) (p : Play β)

/-- `D` records the list `L` with the digest `dg`. The cell of the list's code has the digest `dg`. Each entry's key input
has 244 words, and its cell has the key digest that the entry holds. -/
def Digests (L : List (KDefine.Entry sorts)) (dg : sorts.Dig) : Prop :=
  digOf (frame d) D () (frame d).msgLab ((frame d).code (L.map Prod.snd)) = some dg ∧
    ∀ x ∈ L, (base d).isKey x.1 ∧ digOf (frame d) D () (base d).keyLab x.1 = some x.2.2.1

/-- `com` is the descriptor of the commitment that message 0 of `st` holds: the constants `y.pre`, then the `y.coms` words
after the constants of the class. -/
def Kind.Under (y : Kind) (st : Start sorts) (com : List K) : Prop :=
  com = y.pre.map Fields.word ++ cut (y.words 0 st.msg) y.cls.before.length y.coms

/-- `system` says that the system is in `ys`, that c < k and that the numbers of the table's salt are below 2^64, and
`entries` says that list c has 1 to 2^ln - 16 entries and that `D` records it with its digest. `root` says that the
descriptor has fewer than 2^24 words and that `D` gives it the digest `p.root` under the table's salt, tag 0 and
domain 0x1d. `reg` says that, if the class admits the start of the inner proof and it lies under this descriptor, then
`D` hashes the inputs `p.word` at the commitment's positions and the rows of tree 0 are the pair table of `p.a` and
`p.b`. -/
structure Ruled : Prop where
  system : p.y ∈ ys ∧ p.c < p.y.pinned.k ∧ ∀ x ∈ p.ts, x < 2 ^ 64
  entries : 1 ≤ (p.list p.c).length ∧ (p.list p.c).length ≤ 2 ^ p.y.pinned.ln - 16 ∧ Digests d D (p.list p.c) (p.dg p.c)
  root : p.com.length < 2 ^ 24 ∧ digOf (frame d) D () (label 0 0x1d) (salted (saltOf p.ts) p.com) = some p.root
  reg : p.y.kind.Admits p.inner.start → p.y.kind.Under p.inner.start p.com →
    (Hashed (game ys d).frame D (.first p.inner.start) fun x =>
      if (game ys d).frame.isCom p.inner.start x then some (p.word x) else none) ∧
    IsC0 (wordOfCell (foldReader ys)) ((p.y.kind.head p.inner.start).on [] p.a p.b)
      ((reading (innerReader ys d) (foldReader ys)).frame.rows p.inner.start (fun x => {p.word x}) 0)

/-- `good` says that the words `p.σ` meet each row, each call of the permutation and each AND of the recording. `key`,
`root` and `salt` say that statement words 2..9, 9..16 and 16..23 are the system's key, the digest of the descriptor
and the fold's salt. `payload` says that the 23 words of inner proof c are 16 plus the list's length, its digest, its
salt, a point z, and the value of the list's record table at the slot point z^(2^(13+i)) and the address point
z^(2^i). -/
structure Meets : Prop where
  good : Good (unit p.u) p.σ (p.y.whole p.ts).2
  key : said p.σ 2 7 = List.ofFn p.y.pinned.name
  root : said p.σ 9 7 = List.ofFn p.root
  salt : said p.σ 16 7 = List.ofFn p.foldSalt
  payload : let o := p.y.dims.payload + 23 * p.c
    let z := Fold.el limbs embAlg (said p.σ (o + 15) 4)
    p.σ (stmt o) = Fields.word (16 + (p.list p.c).length) ∧ said p.σ (o + 1) 7 = List.ofFn (p.dg p.c) ∧
    said p.σ (o + 8) 7 = List.ofFn (p.salt p.c) ∧
    Fold.el limbs embAlg (said p.σ (o + 19) 4) = pt (foldReader ys).X p.y.pinned.ln
      (rowsOf ((foldReader ys).pairs (p.list p.c))) (fun i => z ^ 2 ^ (13 + i)) fun i => z ^ 2 ^ i

/-- The recording has a result for inner proof c, and `D` agrees with the permutation `p.u` on the calls of the native
runs. These are the descriptor that the circuit hashes, each round of `p.inner` and `p.fold`, which list the rounds of
the two runs under their salts and tags, and each opened row and node of proof c. Tree 0 and the descriptor use the
table's salt, other trees use the list's salt, and each hashed input has fewer than 2^24 words. -/
def Recorded : Prop :=
  let X := unit p.u
  let hash (s : Salt) (tag dom : ℕ) (w : List K) := w.length < 2 ^ 24 ∧ Agrees X D (cell s tag dom w)
  ∃ l ∈ (p.y.whole p.ts).1.1[p.c]?, hash (saltOf p.ts) 0 0x1d (l.hashed.map (vk p.σ)) ∧
    (let t := p.y.ran X p.σ l.left;
      Lists X (p.salt p.c) (Fields.word p.y.kind.cls.tag) p.inner t.last.ended ∧
      (∀ ch ∈ p.inner.prefixes, Agrees X D ch.last) ∧ ∀ o ∈ t.opened,
        let s := if o.tree = 0 then saltOf p.ts else p.salt p.c
        hash s d.tag (p.y.kind.cls.doms o.tree).1 o.row ∧
        ∀ w ∈ o.kids, hash s d.tag (p.y.kind.cls.doms o.tree).2 w) ∧
    Lists X p.foldSalt (Fields.word 65534) p.fold (view X p.σ (p.y.whole p.ts).1.2).ended ∧
    ∀ ch ∈ p.fold.prefixes, Agrees X D ch.last

/-- The rounds of the chain match `y.cuts` one by one. Each round has the fixed number of calls, and each call is the
fixed number of its first words padded by `fill`. -/
def Kind.Cut (y : Kind) (ch : Chain sorts) : Prop :=
  List.Forall₂ (fun (c : Chain sorts) (cut : List ℕ) => let u := (WalkGame.lastMsg c).2.1.reverse
    u.length = cut.length ∧ (List.zipWith List.take cut u).map fill = u) ch.prefixes.reverse y.cuts

/-- The native verifier of the fold `f` runs the chain `ch` to its end and leaves the accumulator `acc`. The start is no
start of an inner proof, the fold's reader admits it with `f`, the chain is linked in `D`, and after the draw of its
last cell no coordinate is left and the round number is the length of `ClaimFold.order`. The point of `acc` is the
point drawn, and its value times the weight of the claims at that point equals the running claim. -/
def Folded (ch : Chain sorts) (f : FoldGame.Any.Fold sorts E4) (acc : (Fin (f.MU + f.M + 6) → E4) × E4) : Prop :=
  let R := foldReader ys
  ¬ (game ys d).frame.inner ch.start ∧ R.Admits ch.start f ∧ (frame d).Linked D ch ∧ ∃ u ∈ D ch.last,
    let s := FoldGame.Any.state R f ch (ch.vals D) (R.draw u)
    s.todo = [] ∧ ch.round = (order f.MU f.M f.Cz).length ∧ acc.1 = s.Q ∧
      acc.2 * ClaimFold.weight f.S s.γ f.P s.Q = s.claim

/-- The rows of the system's inner verifier force a native run, for every function `u` in the place of the permutation and
all words `σ` that meet the rows. It assumes that the numbers of `ts` are below 2^64, that `own` and `dg` have seven
entries, and that `own`, `dg`, `com` and `cnt` evaluate to words. Then some `L` has the six claims, the slot point,
the address point and the value that the circuit leaves, and `Forces` holds for the run with `L` as its output, under
the list's and the table's salts. -/
def System.Forced (y : System β) : Prop :=
  let s := y.pinned
  ∀ u σ ts own dg com cnt, Spec (unit u) σ (y.verify ts own dg com cnt) fun o =>
    (∀ x ∈ ts, x < 2 ^ 64) → own.length = 7 → dg.length = 7 → (∀ a ∈ own ++ dg ++ com ++ [cnt], IsWord σ a) → ∃ L : Gm.InnerK E4,
      o.claims.map (fun x => (x.1.map (Walk.val embAlg σ), Walk.val embAlg σ x.2)) = (List.range 6).map (fun i =>
        let c := claimK s.MU s.M s.Cz s.ln 0 L i; (List.ofFn c.1, c.2)) ∧
      o.slot.map (Walk.val embAlg σ) = (List.range s.ln).map L.cs ∧
      o.row.map (Walk.val embAlg σ) = (List.range 13).map L.cw ∧ Walk.val embAlg σ o.value = L.Pv ∧
      Forces (unit u) y.kind.cls y.kind.clearAt y.kind.steps s.MU s.M s.Cz s.key
        (fun i => vk σ (own.getD i [])) (fun i => vk σ (Any.tableSalt ops ts i)) (com.map (vk σ)) (vk σ cnt) (dg.map (vk σ))
        { y.ran (unit u) σ o with left := L }

/-- The size class is one of the pinned classes with the pinned columns `Inner.Any.cols₁`, its transcript tag is below
2^16 and differs from 65534, and its tree tag and domains are those of `d`. Its steps are `Sound` after a message 0 of
`y.len` words, and the first part of their `lead` is zero. For each s with 16 < s <= 2^n, the steps have as many
rounds as the inner verifier, place the cap of each tree from tree 2 on in that tree's round, and follow `innerQ`. -/
def Kind.Ok (y : Kind) : Prop :=
  let c := y.cls
  (c.pins, c.tabs) ∈ Any.pinnedClasses ∧ c.ids₁ = Any.cols₁ ∧
  c.tag < 2 ^ 16 ∧ c.tag ≠ 65534 ∧ c.treeTag = d.tag ∧ c.inner = d.leaf ∧ c.node = d.node ∧
  c.regLeaf = d.regLeaf c.pins.n ∧ c.regNode = d.regNode c.pins.n ∧ Sound y.len y.steps ∧
  (lead y.steps).1 = 0 ∧ ∀ s clear ρ, 16 < s → s ≤ 2 ^ c.pins.n →
    let Z := (c.head y.clearAt s clear).on ρ 0 0
    Walk.rounds y.steps = innerRounds Z ∧
    (∀ b : Labels sorts, (sites 0 y.len y.steps).map (fun x => (x.1, x.2.1)) =
      ((trees b Z).zipIdx.drop 2).map fun t => (t.2, t.1.round)) ∧
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K), FollowsQ (innerQ wd e4 Z) y.steps

/-- The tests on the list of systems. `systems` says that each system is `Tested`, has Cz + 24 <= 905, has the slot bits
of its size class, and satisfies `Kind.Ok` and `System.Forced`, while `keys` and `kinds` say that a key names one
pinned system and that a start cell has at most one size class. `msgList` fixes the domain of lists as 0x2a, and
`doms` says that all domains are below 2^24, that those of lists and keys differ, and that the domains of trees differ
from both. -/
structure Ok : Prop where
  systems : ∀ y ∈ ys, Tested y.pinned ∧ y.pinned.Cz + 24 ≤ 905 ∧ y.pinned.ln = y.kind.cls.pins.n ∧
    y.kind.Ok d ∧ y.Forced
  keys : ∀ y ∈ ys, ∀ y' ∈ ys, y.pinned.name = y'.pinned.name → y.pinned = y'.pinned
  kinds : ∀ y ∈ ys, ∀ y' ∈ ys, ∀ st, y.kind.Admits st → y'.kind.Admits st → y.kind = y'.kind
  msgList : d.msgList = 0x2a
  doms : d.msgList < 2 ^ 24 ∧ d.key < 2 ^ 24 ∧ d.key ≠ d.msgList ∧ ∀ x,
    (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
    x < 2 ^ 24 ∧ x ≠ d.msgList ∧ x ≠ d.key

/-- For systems that pass `Ok` and a run that satisfies `Ruled`, `Meets` and `Recorded`, one of three cases holds. First,
`D` has a clash in `game ys d`: two cells of one label with one digest. Second, the native fold runs `p.fold` on some
inputs to the accumulator of the statement, and one of its input claims is false for the extension of the system's
tables. Third, `foldGame (foldReader ys) (game ys d)` accepts inner proof c on its list with the inputs `p.word` and
some openings, its start is admitted, has the list's salt and lies under the descriptor `p.com`, and its rounds have
the calls that the class fixes. In this case its head has the count 16 plus the list's length and the digest words of
the run that the circuit's words give. -/
def ThreeStmt : Prop :=
  ∀ (β : Type) (ys : List (System β)) (d : Doms) D (p : Play β), Ok ys d → Ruled ys d D p → Meets ys p →
    Recorded d D p → let s := p.y.pinned
    (game ys d).system.ST D ∨
    (∃ L, Folded ys d D p.fold ⟨s, L⟩ (Fold.acc (unit p.u) embAlg p.σ (s.MU + s.M + 6)) ∧
      ∃ j, ¬ ClaimFold.Holds (entrySum s.MU s.M s.key) (FoldGame.Any.Fold.P ⟨s, L⟩ j, FoldGame.Any.Fold.v ⟨s, L⟩ j)) ∨
    ((∃ opened, (foldGame (foldReader ys) (game ys d)).Accepted D ⟨p.inner, [p.list p.c], p.word, opened⟩) ∧
      p.y.kind.Admits p.inner.start ∧ p.inner.start.msg.1 = p.salt p.c ∧ p.y.kind.Under p.inner.start p.com ∧
      p.y.kind.Cut p.inner ∧ ∀ l ∈ (p.y.whole p.ts).1.1[p.c]?, p.y.kind.head p.inner.start =
        p.y.kind.cls.head p.y.kind.clearAt (16 + (p.list p.c).length) (p.y.ran (unit p.u) p.σ l.left).clear)

/-- It bounds the chance of the bad event `FoldGame.Any.Miss` of the fold's reader and the game of inner proofs, for a
uniform hash on whole cells. It assumes that the types `Mem`, `Cell sorts` and `sorts.Val` are finite. It also assumes
that the systems pass `Ok`, that the program `P` keeps the caps `P.Caps q l n`, and that the initial state `ψ` has
mass 1. For all positive a and e, the chance is at most the square of `yK caps 1008 q l n` at n / 2^218, a and e. If q
= 0, it is at most n / 2^218 + (b + 1) n^2 / 2^449, where b is `caps.β`. -/
def BoundStmt : Prop :=
  ∀ (β Mem : Type) [Fintype Mem] [Fintype (Cell sorts)] [Fintype sorts.Val] (ys : List (System β)) (d : Doms) (k : ℕ)
    (P : Prog (Cell sorts) sorts.Val Mem k) (ψ : Reg (Cell sorts) sorts.Val Mem k → ℂ) (q l n : ℕ),
    Ok ys d → P.Caps q l n → mass ψ = 1 → let Bad := FoldGame.Any.Miss (foldReader ys) (game ys d)
    (∀ a e : ℝ, 0 < a → 0 < e → P.prob ψ Bad ≤ yK caps 1008 q l n (n / 2 ^ 218) a e ^ 2) ∧
    (q = 0 → P.prob ψ Bad ≤ n / 2 ^ 218 + (caps.β + 1) * n ^ 2 / 2 ^ 449)

end Aggregate.Iop.Fidelity.Shown.Any
