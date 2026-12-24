import Aggregate.Circuit.Statement.Fidelity.ParameterMeaning
/-! # The database of inner-hash calls

This module builds a database that records the inputs of the inner hash that Register and the challenger call, each
with its value under a given model of the permutation, and no other input. For steps 7 and 8 of Register it defines
the rows of a key table with the ring digest (section 1 of specs/two-layer-variants.md), the table's tree, the
descriptors, the tree of shards and the list of inputs hashed. It rebuilds the transcript chains of a `Play` from the
permutation that the play records, and lists the challenger's inputs: the message digests, the transcript rounds of
the named inner proof and of the fold, the descriptor with its path, and the opened rows with the nodes on their
paths. The definition `built` computes
`top` and the message digests
with the given model
of the permutation. -/
open Aggregate.Circuit.Ring Aggregate.Iop.Events Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.KeyLists Aggregate.Iop.Oracle

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Placement
open Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Circuit
open Aggregate.Iop.Fields (K E4)

/-- The value that the permutation model `X` gives the hash input `c`: a chaining value and output words. For a `hash`
input the chaining value is zero, and the output words are the seven words of the digest, then zeros. For a round
input they are the next chaining value from `enter` and the words of `stream`, run from the initial state for `start`
and from the given chaining value for `step`. -/
noncomputable def value (X : Model K Q) (c : Oracle.Cell Shown.sorts) : Shown.sorts.Val :=
  let round (cap : List K) (m : Shown.sorts.Msg) : Shown.sorts.Val :=
    (fun i => (enter X cap m.1).getD i 0, fun p => stream X cap m.1 p)
  match c with
  | .hash s l w => (0, fun p => if p.val < 7 then hashT X (Shown.wide s) l.2 l.1 w.1 p else 0)
  | .start st => round (ivFs X (Shown.wide st.salt) st.tag) st.msg
  | .step k m => round (List.ofFn k) m

/-- The database that maps each hash input in `A` to its `value` under `X`. It records no other input. -/
noncomputable def asked (X : Model K Q) (A : List (Oracle.Cell Shown.sorts)) : Compressed.DB (Oracle.Cell Shown.sorts) Shown.sorts.Val :=
  fun c => if c ∈ A then some (value X c) else none

/-- `hashed` gives the seven words of Hash(w, dom, tag), or of HashCounted(w, dom, tag) at domain 0x29, under the salt `s` and the model `X`. Note that `tag` comes before
`dom` in its arguments. -/
noncomputable def hashed (X : Model K Q) (s : Shown.sorts.Salt) (tag dom : ℕ) (w : List K) : List K :=
  (List.range 7).map (hashT X (Shown.wide s) dom (word tag) w)
/-- The input of the inner hash for the call Hash(w, dom, tag) under the salt `s`. Its label is made from `tag` and `dom`,
and its words are `input w`. -/
noncomputable def cell (s : Shown.sorts.Salt) (tag dom : ℕ) (w : List K) : Oracle.Cell Shown.sorts :=
  .hash s (label tag dom) (input w)

/-- Coefficient `u` of row `c` of the key table of shard `S` at offset `i` in half `π`, where rows 0 to 35 use the key
`S.pk i` below `S.nKeys` and `S.absent` from there on. In half 0, row 5 k + p below 30 is NTT^-1 of entry (k, p) of
the matrix that `eA` expands, row 30 + k is -2^13 t1[k] mod q and row 36 is the row of tr from `Decode.rowTR`, while
in any other half these 37 rows are zero. In each half, rows 37 to 52 hold part c - 37 of `S.a i` and rows from 53 on
hold part c - 53 of `S.b i`, modulo the half's prime. -/
noncomputable def rowsOf (eA : Expand) (S : Decode.Shard) (π i c u : ℕ) : ℤ :=
  let key := pkDecode (if i < S.nKeys then S.pk i else S.absent)
  if 53 ≤ c then Decode.part (S.b i) (c - 53) u % Decode.qHalf π
  else if 37 ≤ c then Decode.part (S.a i) (c - 37) u % Decode.qHalf π
  else if π ≠ 0 then 0 else if c = 36 then Decode.rowTR S i u
  else if 30 ≤ c then Decode.coef (fun n => -2 ^ 13 * key.2 (Fin.ofNat 6 (c - 30)) n % q) u
  else Decode.coef (rep (intt (eA key.1 (Fin.ofNat 6 (c / 5)) (Fin.ofNat 5 c)))) u

/-- The data of one shard's key-table tree. The field `x` holds its size class and parameters, `rows` holds the key-table
rows by half, offset, row and coefficient, and `salt` holds the list's salt words. -/
structure Tree where
  x : Row
  rows : ℕ → ℕ → ℕ → ℕ → ℤ
  salt : Shown.sorts.Salt

namespace Tree
variable (X : Model K Q) (T : Tree)

/-- The row at index `i` of a shard's key table tree. It inverts the index formula of section 3 of specs/aggregate-inner-proof.md, with rr = 13 - cap, to get
the position (k, y). It lists (276 + np) / 2 words of half 0's values and
then (128 + np) / 2 words of half 1's, two values to a word, as in section 1 of specs/two-layer-variants.md. -/
noncomputable def inner (i : ℕ) : List K :=
  let n := T.x.pins.n
  let r := 13 - T.x.pins.capLog
  let item (π : Fin 2) := leafItem Fields.β ⟨T.rows, ∅, fun _ => [], fun _ _ => 0⟩ n π
    (i / 2 ^ r % 512, i / 2 ^ (9 + r) * 2 ^ r + i % 2 ^ r)
  (List.range ((276 + np n) / 2)).map (item 0) ++ (List.range ((128 + np n) / 2)).map (item 1)

/-- The base-2 logarithms of the step arities, from the cap down to the rows of a tree of depth 22. There is one step of
arity 2 if 22 minus the cap's logarithm is odd, and it is followed by steps of arity 4. -/
def steps : List ℕ :=
  List.replicate ((22 - T.x.pins.capLog) % 2) 1 ++ List.replicate ((22 - T.x.pins.capLog) / 2) 2

/-- The domain of a hash whose input has the steps `rest` below it. It is the key table's row domain when `rest` is empty,
so the input is a row, and the node domain otherwise. Both depend on the size class. -/
def dom (rest : List ℕ) : ℕ := if rest = [] then doms.regLeaf T.x.pins.n else doms.regNode T.x.pins.n

/-- The hash input at index `i` when the steps `rest` lie below it. With no step left it is row `i`. For a step of arity
2^a it joins, in index order, the digests of the children 2^a i + j, each hashed with tag 1 under the list's salt and
the domain of its own level. -/
noncomputable def node : List ℕ → ℕ → List K
  | [], i => T.inner i
  | a :: rest, i => (List.range (2 ^ a)).flatMap fun j =>
      hashed X T.salt 1 (T.dom rest) (node rest (2 ^ a * i + j))

/-- The input of a shard's descriptor hash. It holds the size class's constant prefix words, then the key count `nKeys`,
then the 2^cap digests of the tree's cap in index order. This matches step 7 of registration, where `com` is the key
count followed by the cap. -/
noncomputable def descriptor (nKeys : ℕ) : List K :=
  T.x.c.descPre.map Fields.word ++ Fields.word nKeys ::
    (List.range (2 ^ T.x.pins.capLog)).flatMap fun e =>
      hashed X T.salt 1 (T.dom T.steps) (T.node X T.steps e)

/-- The hash input at position `p` below a shard's `com`. It walks the tree's shape from the cap down through `steps` to
locate the node and returns that node's input. It returns the default input if `p` names no node of the tree. -/
noncomputable def word (p : Oracle.Pos) : Shown.sorts.Ws :=
  (WalkGame.locate (T := Shown.sorts) [⟨0, 0, T.x.pins.capLog, T.steps, label 0 0, label 0 0, 0⟩] p).elim
    default fun a => input (T.node X a.2.1 a.2.2)

/-- The hash calls that build a shard's key table tree up to its cap, each as one input of the inner hash. For each tail
`rest` of `steps`, it lists the 2^(22 - sum of rest) calls on `node rest i`, with tag 1 under the list's salt. The
empty tail gives the 2^22 rows. -/
noncomputable def cells : List (Oracle.Cell Shown.sorts) :=
  T.steps.tails.flatMap fun rest => (List.range (2 ^ (22 - rest.sum))).map fun i =>
    cell T.salt 1 (T.dom rest) (T.node X rest i)

end Tree

variable {Nw : ℕ} (X : Model K Q) (F : Fixed Nw) (keys : List Bytes) (ps : List Vals) (σ : Salt)

/-- The seven salt words of the inner hash, read from the salt bytes `σ`. Word `i` is the `i`-th 8-byte chunk of `σ`, or 0
past its end, passed through `KeyLists.cleared` and taken as a word of the field. -/
noncomputable def saltOf : Shown.sorts.Salt := fun i =>
  word (cleared i ((MessageClaim.chunks8 (List.ofFn σ)).getD i 0).toFin).val
/-- Shard `t` of the key list `keys`, in the size class that the count of keys fixes. Each key is taken at weight 1, and
`ps` supplies the values for the keys' matrices. -/
noncomputable def shard (t : ℕ) : Decode.Shard :=
  (roster F (keys.map fun k => (k, 1)) ps).reg (classOf keys.length) t
/-- The data of the tree over the key table of shard `t`. It holds the first entry of `classes` whose `c.n` equals `ln`
(the nu of the list's size class), the rows `rowsOf` of the shard, and the salt words `saltOf σ`. If no entry matches,
it takes the entry made of `Pins.c8`, `Inner.pins8` and `Inner.Tables.tabs8`. -/
noncomputable def tree (t : ℕ) : Tree :=
  ⟨(classes.find? fun x => x.c.n = (classOf keys.length).ln).getD ⟨Pins.c8, pins8, Tables.tabs8⟩,
    rowsOf F.eA (shard F keys ps t), saltOf σ⟩

/-- The call of Register on `keys`, with the salt words `saltOf σ` and with `depth` = `lc` - `ln` as the height of the
tree of shards. The field `com t` holds the words that the descriptor of shard `t` hashes (the constants of the size
class, the count of keys, the digests of the cap), and it is `none` for a shard with no key. The field `word t` gives
the hash input at each position of that shard's tree. -/
noncomputable def regCall : Events.Call index where
  salt := saltOf σ
  depth := (classOf keys.length).lc - (classOf keys.length).ln
  com t := let n := (shard F keys ps t).nKeys
    if 0 < n then some (input ((tree F keys ps σ t).descriptor X n)) else none
  word t := (tree F keys ps σ t).word X

/-- The seven words of node `j` at height `h` of the tree of shards, under the call's salt. At height 0 the node is the
descriptor of shard `j`: Hash(w, 0x1d, 0) for the words w in `c.com j`, or seven zero words if `c.com j` is `none`.
Above that, the node is Hash(left || right, 0x1e, 0) of nodes 2 j and 2 j + 1 one height lower. -/
noncomputable def indexDig (c : Events.Call index) : ℕ → ℕ → List K
  | 0, t => (c.com t).elim (List.replicate 7 0) fun w => hashed X c.salt 0 0x1d w.1
  | h + 1, j => hashed X c.salt 0 0x1e (indexDig c h (2 * j) ++ indexDig c h (2 * j + 1))

/-- The inputs of the inner hash that steps 7 and 8 of Register call, all under the list's salt. Each shard with a key
gives the input of its descriptor (tag 0, domain 0x1d), then all leaves and nodes of its tree up to the cap. The nodes
of the tree of shards follow by rising height (tag 0, domain 0x1e). -/
noncomputable def regCells : List (Oracle.Cell Shown.sorts) :=
  let c := regCall X F keys ps σ
  ((List.range (2 ^ c.depth)).flatMap fun t => (c.com t).elim [] fun w =>
    cell c.salt 0 0x1d w.1 :: (tree F keys ps σ t).cells X) ++
  (List.range c.depth).flatMap fun h => (List.range (2 ^ (c.depth - 1 - h))).map fun j =>
    cell c.salt 0 0x1e (indexDig X c h (2 * j) ++ indexDig X c h (2 * j + 1))

/-- The fixed parts `F`, with two fields now computed with the permutation of `X`. The field `root` gives word `i` of
`top`, the digest that `indexDig` puts at the top of the tree of shards of `regCall`. The field `dig` gives word `i`
of the digest of a message list, the inner hash of the words `code` under the salt words `s`, tag 1 and domain
`doms.msgList`, which hashes the count of words first. -/
noncomputable def built : Fixed Nw :=
  { F with
    root := fun keys ps σ i => let c := regCall X F keys ps σ
      KeyLists.wd (Ran.num ((indexDig X c c.depth 0).getD i 0))
    dig := fun s code i => KeyLists.wd (Ran.num ((hashed X (fun j => word (s.getD j 0).val) 1 doms.msgList
      (code.map fun w => word w.toNat)).getD i 0)) }

/-- The message of a round: the inputs of its calls, each completed by `fill`. If there are 2^16 calls or more, or some
filled input is not 16 words long, it is the empty message instead. -/
noncomputable def message (r : List (List K)) : Shown.sorts.Msg :=
  if h : (r.map fill).length < 2 ^ 16 ∧ ∀ b ∈ r.map fill, b.length = 16 then ⟨r.map fill, h⟩
  else ⟨[], by simp⟩

/-- The chain that ends with round `r` after the `older` rounds, which are listed newest first. With no older round, it is
a first link from the initial state under salt `s` and `tag`. Otherwise it extends the chain of the older rounds with
the chaining value that `cv` computes over them, and the message of `r`. -/
noncomputable def chainAt (s : Shown.sorts.Salt) (tag : K) (r : List (List K)) :
    List (List (List K)) → Oracle.Chain Shown.sorts
  | [] => .first ⟨s, tag, message r⟩
  | r' :: older => .next (chainAt s tag r' older)
      (fun i => (cv X (ivFs X (Shown.wide s) tag) (r' :: older)).getD i 0) (message r)

/-- The chain of the rounds that the transcript machine `m` has ended, under the salt `s` and the tag `tag`. The head of
`m.ended` is the newest round. If no round has ended, the chain is a first link on the empty round. -/
noncomputable def chainOf (s : Shown.sorts.Salt) (tag : ℕ) (m : Mach K) : Oracle.Chain Shown.sorts :=
  chainAt X s (word tag) (m.ended.headD []) m.ended.tail

/-- `chained` replaces the two transcript chains of the play `p` with those that its permutation model `unit p.u` records.
If inner proof `p.c` exists, the `inner` chain becomes the chain of that proof's transcript run under its size class's
tag. The `fold` chain becomes the chain of the fold's transcript under tag 65534. -/
noncomputable def chained {β : Type} (p : Play β) : Play β :=
  let X := Shown.unit p.u
  { p with
    inner := (p.y.whole.1.1[p.c]?).elim p.inner fun l =>
      chainOf X p.call.salt p.y.kind.cls.tag (p.y.ran X p.σ l.left).last
    fold := chainOf X p.call.salt 65534 (view X p.σ p.y.whole.1.2) }

/-- The hash inputs that the challenger calls. They start with the message digest input of each of the `p.y.pinned.k`
message lists under the call's salt, then the last round of every prefix of the chains `p.inner` and `p.fold`. If inner
proof `p.c` exists, they go on under the call's salt with the input of its shard's descriptor, the nodes of its path
in the tree of shards, and each opened row with the nodes on that row's path. -/
noncomputable def playCells {β : Type} (p : Play β) : List (Oracle.Cell Shown.sorts) :=
  let s := p.call.salt
  (List.range p.y.pinned.k).map (fun j => Cell.hash s (base doms).msgLab ((base doms).code (p.msgList j))) ++
  (p.inner.prefixes ++ p.fold.prefixes).map Oracle.Chain.last ++
  (p.y.whole.1.1[p.c]?).elim [] fun l =>
    cell s 0 0x1d (l.hashed.map (vk p.σ)) :: l.kids.map (fun w => cell s 0 0x1e (w.map (vk p.σ))) ++
    (p.y.ran (Shown.unit p.u) p.σ l.left).opened.flatMap fun o =>
      cell s 1 (p.y.kind.cls.doms o.tree).1 o.row :: o.kids.map (cell s 1 (p.y.kind.cls.doms o.tree).2)

end Aggregate.Iop.Fidelity.Built
