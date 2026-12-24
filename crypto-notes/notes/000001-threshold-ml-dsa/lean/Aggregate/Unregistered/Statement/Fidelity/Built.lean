import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Unregistered.Statement.Fidelity.Pinned
/-! # Hash calls of native runs for unregistered keys

This module computes the native values of the form for unregistered keys with a given model of the permutation of the
inner hash. It builds the pair table with its tree, its descriptor and `top` (section 2 of specs/unregistered-keys.md),
and the digests of keys and of lists (section 3). It also builds the chains of transcript rounds of an inner proof and
of the fold. It lists the inputs of the hash that these computations use, and defines the database that records the
value of each listed input and of no other. -/
open Aggregate.Circuit.Unregistered Aggregate.Iop.Fields Aggregate.Iop.Inner

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript
open Aggregate.Iop.Fidelity.Shown (label wide unit)
open Aggregate.Iop.Fidelity.Shown.Any
open Aggregate.Iop.Fidelity.Pinned.Any (doms)
open Aggregate.Iop.Fidelity.PinsTie.Any (Row classes)
open Aggregate.Iop.FoldGame.Any (Pair muWords)
open Aggregate.Iop.Fields (K E4)

/-- The value that the permutation of `X` gives to one input `c` of the inner hash. A hash input gets a zero first part
and its seven digest words followed by zeros, with the salt taken from `w` and the domain and tag from the label `l`.
A transcript round gets the state `enter` after its message and the words of `stream`, starting from the salted
initial state at a first round and from the state `k` at a later round. -/
noncomputable def value (X : Model K Q) (c : Cell sorts) : sorts.Val :=
  let round (cap : List K) (m : Shown.sorts.Msg) : sorts.Val :=
    (fun i => (enter X cap m.1).getD i 0, fun p => stream X cap m.1 p)
  match c with
  | .hash _ l w => (0, fun p => if p.val < 7 then hashA X w.1 l.2 l.1 w.2.1.1 p else 0)
  | .start st => round (ivFs X (Shown.wide st.msg.1) st.tag) st.msg.2
  | .step k m => round (List.ofFn k) m.2

/-- The database that records each input in the list `A` with its `value` under `X`. It records nothing for any other
input. -/
noncomputable def asked (X : Model K Q) (A : List (Cell sorts)) : Compressed.DB (Cell sorts) sorts.Val :=
  fun c => if c ∈ A then some (value X c) else none

/-- The data that fix the tree of a pair table. The field `x` holds the size class, and `a` and `b` hold the integer
coefficients of the slots' matrices, each a pair of ring elements. The field `salt` holds the salt under which the
tree is hashed. -/
structure Tree where
  x : PinsTie.Any.Row
  (a b : ℕ → ℕ → ℤ)
  salt : Salt

namespace Tree
variable (X : Model K Q) (T : Tree)

/-- The row of the pair table at index `i`. With r = 13 - `capLog`, its position (k, y) has k = floor(i / 2^r) mod 512 and
y = floor(i / 2^(9 + r)) 2^r + (i mod 2^r), which inverts the index of section 3 of specs/aggregate-inner-proof.md.
The row holds (132 + np) / 2 words of half 0 and then (128 + np) / 2 words of half 1, where np counts the power
columns. -/
noncomputable def inner (i : ℕ) : List K :=
  let n := T.x.pins.n
  let r := 13 - T.x.pins.capLog
  let item (π : Fin 2) := Any.leafItem Fields.β ⟨T.a, T.b, [], fun _ _ => 0⟩ n π
    (i / 2 ^ r % 512, i / 2 ^ (9 + r) * 2 ^ r + i % 2 ^ r)
  (List.range ((132 + np n) / 2)).map (item 0) ++ (List.range ((128 + np n) / 2)).map (item 1)

/-- The steps of the tree of 2^22 rows, listed from the cap down to the rows. An entry a means that a node has 2^a
children. The list starts with one entry 1 if 22 - `capLog` is odd, and then has floor((22 - `capLog`) / 2) entries 2. -/
def steps : List ℕ :=
  List.replicate ((22 - T.x.pins.capLog) % 2) 1 ++ List.replicate ((22 - T.x.pins.capLog) / 2) 2

/-- The hash domain at the height that has the steps `rest` below it. It is the size class's domain for rows if `rest` is
empty, and its domain for nodes otherwise. -/
def dom (rest : List ℕ) : ℕ := if rest = [] then doms.regLeaf T.x.pins.n else doms.regNode T.x.pins.n

/-- The words that are hashed at index `i` of the height with the given steps below it. With no step below, they are the
row `i`. With a first step `a`, they are the digests of the children 2^a i + j for j < 2^a in index order, each hashed
under the tree's salt with tag 1 and the domain of the children's height. -/
noncomputable def node : List ℕ → ℕ → List K
  | [], i => T.inner i
  | a :: rest, i => (List.range (2 ^ a)).flatMap fun j =>
      hashed X T.salt 1 (T.dom rest) (node rest (2 ^ a * i + j))

/-- The words that are hashed to `top`: the constants `descPre` of the size class, then the commitment to the pair table.
The commitment is the count of slots 2^n as one word, then the 2^`capLog` digests of the cap in index order. -/
noncomputable def descriptor : List K :=
  T.x.c.descPre.map Fields.word ++ Fields.word (2 ^ T.x.pins.n) ::
    (List.range (2 ^ T.x.pins.capLog)).flatMap fun e =>
      hashed X T.salt 1 (T.dom T.steps) (T.node X T.steps e)

/-- The salted input of the hash at position `p` in the tree below the cap. `WalkGame.locate` turns `p` into the steps
below it and an index, and the result is `node` there with the tree's salt. A position that `WalkGame.locate` does not
place in the tree gets the default value. -/
noncomputable def word (p : Pos) : sorts.Ws :=
  (WalkGame.locate (T := sorts) [⟨0, 0, T.x.pins.capLog, T.steps, label 0 0, label 0 0, 0⟩] p).elim
    default fun a => salted T.salt (T.node X a.2.1 a.2.2)

/-- The inputs of the hash for all rows and nodes of the tree, up to and including the height of the cap. Each tail `rest`
of `steps` names one height, which has 2^(22 - sum of `rest`) indices. Each input has the tree's salt, tag 1 and the
domain of its height. -/
noncomputable def cells : List (Cell sorts) :=
  T.steps.tails.flatMap fun rest => (List.range (2 ^ (22 - rest.sum))).map fun i =>
    Shown.Any.cell T.salt 1 (T.dom rest) (T.node X rest i)

end Tree

variable (X : Model K Q)

/-- The tree of the size class with 2^n slots, for the matrices `a`, `b` and the salt that `ts` gives. It takes the first
entry of `classes` with this `n`, and the class with 2^6 slots if there is none. -/
noncomputable def tree (ts : List ℕ) (a b : ℕ → ℕ → ℤ) (n : ℕ) : Tree :=
  ⟨(classes.find? fun x => x.c.n = n).getD ⟨Pins.Any.c6, Any.any6, Any.Pin.tabs6⟩, a, b, Shown.Any.saltOf ts⟩

/-- `tableCells` lists the inputs of the hash that build the pair table's commitment and its digest: the descriptor, with
tag 0 and domain 0x1d, then all rows and nodes of the tree. `top` is the seven-word digest of that descriptor. All
these calls use the salt that `ts` gives. -/
noncomputable def tableCells (ts : List ℕ) (a b : ℕ → ℕ → ℤ) (n : ℕ) : List (Cell sorts) :=
  Shown.Any.cell (Shown.Any.saltOf ts) 0 0x1d ((tree ts a b n).descriptor X) :: (tree ts a b n).cells X
@[inherit_doc tableCells] noncomputable def top (ts : List ℕ) (a b : ℕ → ℕ → ℤ) (n : ℕ) : Fin 7 → K :=
  fun i => hashA X (Shown.Any.saltOf ts) 0x1d (Fields.word 0) ((tree ts a b n).descriptor X) i

/-- The words of the key `pk`, read as elements of `K`. Section 3 of specs/unregistered-keys.md gives the
layout of these 244 words. -/
noncomputable def keyInput (pk : List Circuit.Octet) : List K := (keyWords pk).map fun w => Fields.word w.toNat

/-- The entries that a list `L` of pairs (key, mu) gives under the salt `s`. An entry holds the key's salted words, the
salt, the key's digest under domain 0x2b and tag 1, and mu. A pair whose mu is not 64 bytes long gives no entry. -/
noncomputable def entriesOf (s : Salt) (L : List Pair) : List (KDefine.Entry sorts) :=
  L.filterMap fun e => if h : e.2.length = 64 then
    some (salted s (keyInput e.1), s, fun i => hashA X s 0x2b (Fields.word 1) (keyInput e.1) i, ⟨e.2, h⟩) else none

/-- The seven-word digest of the list `L` under the salt `s`. It applies `hashA` with domain 0x2a and tag 1 to the seven
words of each key's digest followed by the words of its mu, pair after pair in the order of `L`. -/
noncomputable def md (s : Salt) (L : List Pair) : Fin 7 → K := fun i => hashA X s 0x2a (Fields.word 1)
  (L.flatMap fun e => (List.range 7).map (hashA X s 0x2b (Fields.word 1) (keyInput e.1)) ++
    (muWords e.2).map fun w => Fields.word w.toNat) i

/-- The inputs of the hash that give the digests of a list with entries `E`. The first is the code of the whole list under
the label `msgLab`. Then each entry gives its salted key words under the label `keyLab`. -/
noncomputable def listCells (E : List (KDefine.Entry sorts)) : List (Cell sorts) :=
  .hash () (Shown.Any.frame doms).msgLab ((Shown.Any.frame doms).code (E.map Prod.snd)) :: E.map fun x => .hash () (base doms).keyLab x.1

/-- The chain of transcript rounds that ends with the round `r` and follows the given older rounds, which are listed
newest first. With no older round, the chain is a first round with the tag, the salt `s` and the message of `r`.
Otherwise it extends the chain of the older rounds by the message of `r`, at the state `cv` that these rounds reach
from the salted initial state. -/
noncomputable def chainAt (s : Salt) (tag : K) (r : List (List K)) : List (List (List K)) → Chain sorts
  | [] => .first ⟨(), tag, s, message r⟩
  | r' :: older => .next (chainAt s tag r' older)
      (fun i => (cv X (ivFs X (Shown.wide s) tag) (r' :: older)).getD i 0) (0, message r)

/-- The chain of the rounds that the machine `m` has ended, under the salt `s` and the given tag. If `m` has ended no
round, the chain is one first round with no words. -/
noncomputable def chainOf (s : Salt) (tag : ℕ) (m : Mach K) : Chain sorts :=
  chainAt X s (Fields.word tag) (m.ended.headD []) m.ended.tail

variable {β : Type}

/-- The run that the words `σ` of the circuit of system `y` give for inner proof `c`, with all hashes computed in the
model `limbs`. The descriptor, `top` and the tree's inputs come from the pair table of `a`, `b`, and every list number
gets the entries and the digest of `L` under the salt `s`. The field `inner` is the chain of rounds of inner verifier
`c` run on `σ` (that of an initial machine if the circuit has no proof `c`), and `fold` is the chain of the fold under
`foldSalt` with tag 65534. -/
noncomputable def play (ts : List ℕ) (y : Shown.Any.System β) (a b : ℕ → ℕ → ℤ) (L : List Pair) (s foldSalt : Salt) (σ : ℕ → K)
    (c : ℕ) : Play β where
  ts := ts
  y := y
  com := (tree ts a b y.pinned.ln).descriptor limbs
  root := top limbs ts a b y.pinned.ln
  word := (tree ts a b y.pinned.ln).word limbs
  a := a
  b := b
  list _ := entriesOf limbs s L
  salt _ := s
  dg _ := md limbs s L
  foldSalt := foldSalt
  u := limbs.U
  σ := σ
  c := c
  inner := chainOf limbs s y.kind.cls.tag (((y.whole ts).1.1[c]?).elim (Mach.init limbs 0 0) fun l => (y.ran limbs σ l.left).last)
  fold := chainOf limbs foldSalt 65534 (view limbs σ (y.whole ts).1.2)

/-- The inputs of the hash that the run `p` uses beside those of the pair table. They are the inputs for the digests of
list `p.c` and the rounds of the fold, then, if the circuit has an inner proof `p.c`, the descriptor that the circuit
hashes, the rounds of that proof, and the row and nodes of each opening. An opening in tree 0 takes the salt that
`p.ts` gives, and an opening in any other tree takes the salt of list `p.c`. -/
noncomputable def playCells (p : Play β) : List (Cell sorts) :=
  listCells (p.list p.c) ++ p.fold.prefixes.map Chain.last ++
  ((p.y.whole p.ts).1.1[p.c]?).elim [] fun l => Shown.Any.cell (Shown.Any.saltOf p.ts) 0 0x1d (l.hashed.map (vk p.σ)) ::
    (p.inner.prefixes.map Chain.last ++ (p.y.ran (Shown.unit p.u) p.σ l.left).opened.flatMap fun o =>
      let s := if o.tree = 0 then Shown.Any.saltOf p.ts else p.salt p.c
      Shown.Any.cell s 1 (p.y.kind.cls.doms o.tree).1 o.row :: o.kids.map (Shown.Any.cell s 1 (p.y.kind.cls.doms o.tree).2))

end Aggregate.Iop.Fidelity.Built.Any
