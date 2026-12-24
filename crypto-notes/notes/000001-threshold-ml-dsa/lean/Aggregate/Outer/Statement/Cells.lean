import Aggregate.Outer.Statement.Chains
/-! # The outer verifier as a game on hash inputs

This module models the check of an outer proof as a game on inputs of the outer hash: the row, node and round calls of
section 3 of specs/aggregate-proof-system.md, and the call on the key list's header in section 3 of specs/moraine-two-layer.md. It
defines chains of round calls, the inputs that a chain reads in a database, and the round-by-round premise on each
system's verifier. It also defines the event that a check accepts while the extractor fails. The statements at the end
claim that inputs read are unique without a clash and that, under `Rules` (with `N.Ok` for the round errors), each
round meets its error and an accepting check lets the extractor succeed on a database outside the bad event `PP`. The
last statement, `RootObStmt`, takes `Rules`, `N.Ok`, `Charges`, `P.Caps` and a state of mass 1: with the quantum bound
`ObLift` it bounds the chance that a check accepts while the extractor fails or no witness exists, and it bounds the
first of these events without `ObLift` when q = 0. -/
open Compressed

open Classical

namespace Aggregate.Iop.Compile

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Chains

/-- The types that hash inputs and values are built from. `Row` is a committed row, `Msg` a round's message, `Keys` a key
list, `Dig` a tree digest, `CV` a chaining value (also the value of the key-list call), `Val` an output of the hash,
`Y` the part of a round's output that holds the grinding word and the draws, and `Wit` a witness. `zero` is the
chaining value that round 0 takes. -/
structure Sorts where
  (Row Msg Keys Dig CV Val Y Wit : Type)
  zero : CV

/-- The tree byte of a row call or a node call of the outer hash. -/
abbrev Tree := Fin 256
/-- The 32-bit index of a row call or a node call of the outer hash. -/
abbrev Index := Fin (2 ^ 32)
/-- The system byte of a round call of the outer hash. -/
abbrev Cls := Fin 256
/-- The 16-bit round number of a round call of the outer hash. -/
abbrev RoundNumber := Fin (2 ^ 16)

/-- A place in a committed tree. It holds the tree byte, the height, and the index within that height. -/
structure Pos where
  tree : Tree
  height : Fin 256
  index : Index

/-- One input of the outer hash. `leaf` is a row call with its tree, index and row at height 0, and `node` is a node call
with its position and its two child digests. `keys` is the call on the key list, which the outer proof makes as the
identifier call on the header's bytes, and `round` is a round call with its system byte, round number, chaining value
and message. -/
inductive Cell (T : Sorts)
  | leaf (tree : Tree) (index : Index) (row : T.Row)
  | node (p : Pos) (left right : T.Dig)
  | keys (list : T.Keys)
  | round (cls : Cls) (i : RoundNumber) (cv : T.CV) (msg : T.Msg)

/-- The label of a hash input. It is a tree position, a system byte with a round number, or the key-list call, whatever
the input's length. -/
inductive Label
  | pos (p : Pos)
  | round (cls : Cls) (i : RoundNumber)
  | keys

variable {T : Sorts}

/-- The label of an input. A row call has its position at height 0, a node call its own position, the key-list call
`keys`, and a round call its system byte and round number. -/
def Cell.label : Cell T → Label
  | .leaf t x _ => .pos ⟨t, 0, x⟩
  | .node p _ _ => .pos p
  | .keys _ => .keys
  | .round c i _ _ => .round c i

/-- The inputs of a chain of round calls of one system. `first` holds the system byte and the message of round 0. `next`
extends a chain by a round number, the chaining value that round takes, and its message. -/
inductive Chain (T : Sorts)
  | first (cls : Cls) (msg : T.Msg)
  | next (ch : Chain T) (i : RoundNumber) (cv : T.CV) (msg : T.Msg)

namespace Chain

/-- The system byte of a chain, taken from its round 0. -/
def cls : Chain T → Cls
  | first c _ => c
  | next ch _ _ _ => ch.cls

/-- The number of the chain's last round, which is 0 for `first`. -/
def num : Chain T → RoundNumber
  | first _ _ => 0
  | next _ i _ _ => i

/-- The message of the chain's last round. -/
def msg : Chain T → T.Msg
  | first _ m => m
  | next _ _ _ m => m

/-- The chain cut back to round 0 alone, which holds message 0. -/
def start : Chain T → Chain T
  | first c m => first c m
  | next ch _ _ _ => ch.start

/-- The round call of the chain's last round. Round 0 takes the chaining value `T.zero`, and a later round takes the
chaining value stored in its `next`. -/
def last : Chain T → Cell T
  | first c m => .round c 0 T.zero m
  | next ch i k m => .round ch.cls i k m

/-- The round calls of a chain, from the last round down to round 0. -/
def cells : Chain T → List (Cell T)
  | first c m => [(first c m).last]
  | next ch i k m => (next ch i k m).last :: ch.cells

end Chain

/-- What the verifier gets in one round. `msg` is the round's message, and `words` gives a whole row for each tree and
index. -/
structure Flat (T : Sorts) where
  msg : T.Msg
  words : Tree → Index → T.Row

/-- This is the verifier of one system: `rounds` counts its rounds, `line i` is the error allowed in round i, `commits`
names the round whose message holds a tree's root, `depth` gives a tree's depth, `rowLen` gives its row length from
message 0, `root` parses a tree's root from the message of a given round, and `kd` parses the key-list value from
message 0. `accepts` is the verdict on whole rows, `checks` the verdict on the hashed rows alone, `wit` the witness
relation, `doomed` the doomed prefixes, and `ext` the extractor on the key list, message 0 and the rows of one tree.
`finds` says that extraction succeeds on a first round, by default that `ext` on the rows of tree 1 gives a witness,
and `witnessed` says that success implies that some witness exists. -/
structure Verifier (T : Sorts) where
  rounds : ℕ
  line : ℕ → ℚ
  commits : Tree → Option RoundNumber
  depth : Tree → Fin 256
  rowLen : T.Msg → Tree → ℕ
  root : RoundNumber → T.Msg → Tree → T.Dig
  kd : T.Msg → T.CV
  accepts : T.Keys → List (Flat T × T.Y) → T.Msg → Prop
  checks : T.Keys → List (T.Msg × T.Y) → T.Msg → (Tree → Index → Option T.Row) → Prop
  wit : T.Keys → T.Msg → T.Wit → Prop
  doomed : T.Keys → List (Flat T × T.Y) → Prop
  ext : T.Keys → T.Msg → (Index → T.Row) → T.Wit
  finds : T.Keys → Flat T → Prop := fun l m => wit l m.msg (ext l m.msg (m.words 1))
  witnessed : ∀ l m, finds l m → ∃ w, wit l m.msg w := by exact fun _ _ h => ⟨_, h⟩

/-- Extraction succeeds for the key list `l` on the first round `m`, as the verifier's field `finds` states. By default
this means that `ext`, run on `l`, the message of `m` and the rows of tree 1 in `m`, gives a witness, but a verifier
may also read a second tree that its first message commits. -/
def Verifier.Finds (V : Verifier T) (l : T.Keys) (m : Flat T) : Prop := V.finds l m

/-- The round-by-round premise on a verifier. The empty prefix is doomed for every key list. Take a doomed prefix shorter
than `rounds` and a next message `m`, and suppose the extractor fails on the prefix's first round, or on `m` when the
prefix is empty. Then appending `m` with a uniform stream ends doom with chance at most `line` of the prefix length,
and a doomed prefix of full length never accepts. -/
structure Verifier.RB [Fintype T.Y] (V : Verifier T) : Prop where
  init : ∀ l, V.doomed l []
  step : ∀ l tr m, tr.length < V.rounds → V.doomed l tr →
    ¬ V.Finds l ((tr.map Prod.fst).headD m) →
    chance {y | ¬ V.doomed l (tr ++ [(m, y)])} ≤ V.line tr.length
  final : ∀ l tr m, tr.length = V.rounds → V.doomed l tr → ¬ V.accepts l tr m

/-- The verdict on hashed rows implies the verdict on whole rows. If `checks` holds and each hashed row is the row of its
tree in the round that committed that tree, then `accepts` holds on those rounds. -/
def Verifier.Exact (V : Verifier T) : Prop :=
  ∀ l (tr : List (Flat T × T.Y)) m rows, V.checks l (tr.map fun a => (a.1.msg, a.2)) m rows →
    (∀ t x row, rows t x = some row →
      ∃ i a, V.commits t = some i ∧ tr[i.val]? = some a ∧ a.1.words t x = row) →
    V.accepts l tr m

/-- The positions inside a committed tree. The tree is committed by some round, the height is at most the tree's depth,
and the index is below 2^(depth - height). -/
def Verifier.Placed (V : Verifier T) (p : Pos) : Prop :=
  V.commits p.tree ≠ none ∧ p.height ≤ V.depth p.tree ∧
    p.index.val < 2 ^ ((V.depth p.tree).val - p.height.val)

/-- The data of the game. `dig`, `cv` and `stream` read a digest, a chaining value and a stream from a hash output, and
`len` gives a row's length. `fill` is the fixed row for places that no input resolves, and `V` gives the verifier of
each system byte. -/
structure Game (T : Sorts) where
  dig : T.Val → T.Dig
  cv : T.Val → T.CV
  stream : T.Val → T.Y
  len : T.Row → ℕ
  fill : T.Row
  V : Cls → Verifier T

/-- What one check hashes. It holds its chain of rounds, the words `rest` after the last draw, the key list `list`, the
rows `rows` it reads by tree and index, and the child digests `nodes` of the nodes above them. -/
structure Run (T : Sorts) where
  chain : Chain T
  rest : T.Msg
  list : T.Keys
  rows : Tree → Index → Option T.Row
  nodes : Pos → Option (T.Dig × T.Dig)

/-- The hash inputs of a run outside its chain. They are its rows, its nodes with their child digests, and the call on its
key list, and no round call. -/
def Run.Hashes (r : Run T) : Cell T → Prop
  | .leaf t x row => r.rows t x = some row
  | .node p a b => r.nodes p = some (a, b)
  | .keys l => l = r.list
  | .round _ _ _ _ => False

namespace Game

variable (G : Game T) (D : DB (Cell T) T.Val)

/-- The part of an output that another input can hold. It is the digest for row and node calls, and the chaining value for
the key-list call and round calls. -/
def key : Cell T → T.Val → T.Dig ⊕ T.CV
  | .leaf _ _ _, u => .inl (G.dig u)
  | .node _ _ _, u => .inl (G.dig u)
  | .keys _, u => .inr (G.cv u)
  | .round _ _ _ _, u => .inr (G.cv u)

/-- The value that an input holds for a label, if any. A node holds the digest of its left or right child, by the parity
of the child's index, and a round call holds the root of each tree its round commits at that tree's top position. A
round call also holds the previous round's chaining value, and round 0 holds the key-list value; rows and all other
pairs hold nothing. -/
noncomputable def field : Cell T → Label → Option (T.Dig ⊕ T.CV)
  | .node p a b, .pos p' =>
    if p.tree = p'.tree ∧ p.height.val = p'.height.val + 1 ∧ p.index.val = p'.index.val / 2 then
      some (.inl (if p'.index.val % 2 = 0 then a else b)) else none
  | .round c i _ m, .pos p =>
    if (G.V c).commits p.tree = some i ∧ p.height = (G.V c).depth p.tree ∧ p.index = 0 then
      some (.inl ((G.V c).root i m p.tree)) else none
  | .round c i k _, .round c' i' => if c = c' ∧ i.val = i'.val + 1 then some (.inr k) else none
  | .round c i _ m, .keys => if i = 0 then some (.inr ((G.V c).kd m)) else none
  | _, _ => none

/-- Every round of the chain before the last lies in `D`. Each round number is one more than the one before, and each
round takes the chaining value of the previous round's output. -/
def Linked : Chain T → Prop
  | .first _ _ => True
  | .next ch i k _ => Linked ch ∧ i.val = ch.num.val + 1 ∧ ∃ u, D ch.last = some u ∧ G.cv u = k

/-- The inputs that may resolve a pointer of the chain. A row fits if its length is the row length that the system and
message 0 fix for its tree, a node fits if its height is not 0, and the key-list call always fits. No round call fits. -/
def Fits (ch : Chain T) : Cell T → Prop
  | .leaf t _ row => G.len row = (G.V ch.cls).rowLen ch.start.msg t
  | .node p _ _ => p.height ≠ 0
  | .keys _ => True
  | .round _ _ _ _ => False

/-- The inputs that a chain reads in `D`. They are the chain's own round calls, and, by descent, each fitting input in `D`
whose output fills the field that an input already read holds for its label. -/
inductive Reads (ch : Chain T) : Cell T → Prop
  | own {c} : c ∈ ch.cells → Reads ch c
  | down {c' c u} : Reads ch c' → G.Fits ch c → D c = some u →
      G.field c' c.label = some (G.key c u) → Reads ch c

/-- The chain's last round as the verifier sees it. It holds the last message and, for each tree that this round commits,
the rows that the chain reads. All other places hold `fill`. -/
noncomputable def flat (ch : Chain T) : Flat T where
  msg := ch.msg
  words t x := if h : (G.V ch.cls).commits t = some ch.num ∧ ∃ row, G.Reads D ch (.leaf t x row)
    then h.2.choose else G.fill

/-- The rounds before the last, each with its view by `flat` and the stream of its output in `D`. A round whose call has
no value in `D` is left out. -/
noncomputable def past : Chain T → List (Flat T × T.Y)
  | .first _ _ => []
  | .next ch _ _ _ => past ch ++ ((D ch.last).map fun u => (G.flat D ch, G.stream u)).toList

/-- A check could run on the chain with the key list `l`. The chain is linked in `D`, its last round number is below the
system's count of rounds, and it reads the key-list call on `l`. -/
def Ready (ch : Chain T) (l : T.Keys) : Prop :=
  G.Linked D ch ∧ ch.num.val < (G.V ch.cls).rounds ∧ G.Reads D ch (.keys l)

/-- Extraction succeeds for the key list `l` on round 0 of the chain, as the field `finds` of the system's verifier
states. Its input is `flat` of round 0 alone: message 0, the rows read in `D` under the roots of that round, and the
fixed row `fill` at all other places. By default success means that `ext` on the rows of tree 1 gives a witness for
message 0, and in every case it implies that a witness exists. -/
def Finds (ch : Chain T) (l : T.Keys) : Prop := (G.V ch.cls).Finds l (G.flat D ch.start)

/-- A chain is bad in `D` if it is ready for some key list `l` and its prefix is doomed while the extractor fails. In
addition the output of its last round lies in `D` and ends doom. -/
def bad (ch : Chain T) : Prop :=
  ∃ l, G.Ready D ch l ∧ (G.V ch.cls).doomed l (G.past D ch) ∧ ¬ G.Finds D ch l ∧
    ∃ u, D ch.last = some u ∧
      ¬ (G.V ch.cls).doomed l (G.past D ch ++ [(G.flat D ch, G.stream u)])

/-- The run keeps the framing rules in `D`. Its chain is linked and has exactly the system's count of rounds. Each other
input it hashes fits the chain, lies in `D`, and has its key in the field of a hashed input or of a round of the
chain. -/
def Tied (r : Run T) : Prop :=
  G.Linked D r.chain ∧ r.chain.num.val + 1 = (G.V r.chain.cls).rounds ∧
    ∀ c, r.Hashes c → G.Fits r.chain c ∧ ∃ u c', D c = some u ∧
      (r.Hashes c' ∨ c' ∈ r.chain.cells) ∧ G.field c' c.label = some (G.key c u)

/-- The check accepts on the values that `D` holds. The run is tied, and `checks` holds on the past rounds, the last round
with the stream of its output, the words `rest` and the hashed rows. -/
def Accepted (r : Run T) : Prop :=
  G.Tied D r ∧ ∃ u, D r.chain.last = some u ∧ (G.V r.chain.cls).checks r.list
    (((G.past D r.chain).map fun a => (a.1.msg, a.2)) ++ [(r.chain.msg, G.stream u)]) r.rest r.rows

/-- Some check accepts on the recorded database `D` while the extractor, run on the measured database `D'`, gives no
witness. -/
def Err (D' : DB (Cell T) T.Val) : Prop := ∃ r, G.Accepted D r ∧ ¬ G.Finds D' r.chain r.list

/-- Some run that the check accepts, on the values that `D` holds, has a key list and a first message for which no witness
exists. This is the soundness event, which the error event also bounds. -/
def Unsound : Prop :=
  ∃ r, G.Accepted D r ∧ ∀ w, ¬ (G.V r.chain.cls).wit r.list r.chain.start.msg w

/-- The game as a system for the general soundness bound, with its labels, keys, chains, fields, last inputs, read sets
and bad chains. Position labels carry digests, round labels chaining values, and the key-list label the key-list
value. -/
noncomputable def system : SysFR (Cell T) T.Val where
  Label := Label
  Key := T.Dig ⊕ T.CV
  Ch := Chain T
  label := Cell.label
  key := G.key
  lkind
    | .pos _ => .digest
    | .round _ _ => .cv
    | .keys => .kd
  field := G.field
  last := Chain.last
  rd D ch := {c | G.Reads D ch c}
  bad := G.bad

/-- The function `luck` gives the error charged to a call on one input of the hash, given the recorded database `D`, and
it is never negative. Let `D'` be any database that extends `D`, has no clash (two inputs of one label with one
digest) and holds no value at the last input `ch.last` of a chain `ch`. If `ch` is `Ready` in `D'` for a key list `l`
and the extractor fails there, the charge `luck D ch.last` is at least the round error `line` of the chain's last
round. -/
def Charges (luck : DB (Cell T) T.Val → Cell T → ℚ) : Prop :=
  (∀ D j, 0 ≤ luck D j) ∧ ∀ (D D' : DB (Cell T) T.Val) (ch : Chain T) l, D.Within D' →
    ¬ G.system.sys.ST D' → D' ch.last = none → G.Ready D' ch l → ¬ G.Finds D' ch l →
    (G.V ch.cls).line ch.num ≤ luck D ch.last

end Game

/-- The hypotheses of the soundness bound on a game. A uniform output gives a fixed digest with chance at most `N.r2`, a
fixed chaining value with chance at most `N.cc`, and a uniform stream. Each verifier meets `RB` and `Exact`, and each
of its messages commits at most two trees. Each round's error lies between 0 and `N.κ`, the rounds number at most
`N.R`, and the placed positions at most `N.nb`. -/
structure Rules [Fintype T.Val] [Fintype T.Y] (G : Game T) (N : NumsFR) : Prop where
  digs : ∀ d, chance {u | G.dig u = d} ≤ N.r2
  cvs : ∀ k, chance {u | G.cv u = k} ≤ N.cc
  streams : ∀ y, chance {u | G.stream u = y} = 1 / Fintype.card T.Y
  rb : ∀ c, (G.V c).RB
  exact : ∀ c, (G.V c).Exact
  roots : ∀ c i, Set.encard {t | (G.V c).commits t = some i} ≤ 2
  lines : ∀ c, ∀ i < (G.V c).rounds, 0 ≤ (G.V c).line i ∧ (G.V c).line i ≤ N.κ
  rounds : ∀ c, (G.V c).rounds ≤ N.R
  places : ∀ c, Set.encard {p | (G.V c).Placed p} ≤ N.nb

/-- Take any game and any database `D` that holds no clash. Then two linked chains with the same last cell are equal. A
linked chain also reads at most one cell under each label. -/
def UniqueStmt : Prop :=
  ∀ (T : Sorts) (G : Game T) (D : DB (Cell T) T.Val), ¬ G.system.sys.ST D →
    (∀ ch ch', G.Linked D ch → G.Linked D ch' → ch.last = ch'.last → ch = ch') ∧
    ∀ ch c c', G.Linked D ch → G.Reads D ch c → G.Reads D ch c' → c.label = c'.label → c = c'

/-- Assume `Rules G N` and `N.Ok`. Then the game's system meets every fact that the main bound reads, as `MeetsFR` states.
Also take a chain whose last cell `D` does not hold and that is ready with the list `l`. The system's `lastChance` at
that cell is zero if the extractor finds a witness, and at most the round error `line` of the chain's last round
otherwise. -/
def StepStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] [Fintype T.Y] (G : Game T) (N : NumsFR), Rules G N → N.Ok →
    MeetsFR G.system N ∧ ∀ (D : DB (Cell T) T.Val) (ch : Chain T) l, D ch.last = none →
      G.Ready D ch l → G.system.sys.lastChance D ch.last ≤
        if G.Finds D ch l then 0 else (G.V ch.cls).line ch.num

/-- Assume `Rules G N`, a database `D` outside `PP`, and a run `r` that the check accepts on `D`. Then the extractor gives
a witness for the run's chain and list `r.list`. The key digest that the chain reads resolves to `r.list` alone. Each
row that the check hashed is the only leaf that the chain reads at its place. -/
def LemmaFStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] [Fintype T.Y] (G : Game T) (N : NumsFR) (D : DB (Cell T) T.Val)
    (r : Run T), Rules G N → ¬ G.system.sys.PP D → G.Accepted D r →
    G.Finds D r.chain r.list ∧ (∀ l, G.Reads D r.chain (.keys l) ↔ l = r.list) ∧
    ∀ t x row, r.rows t x = some row → ∀ row', G.Reads D r.chain (.leaf t x row') ↔ row' = row

/-- Assume `Rules G N` and a database `D` that lies within `D'`. If some check accepts on `D` while the extractor fails on
`D'`, then `D'` lies in `PP`. If some check accepts on `D` a statement with no witness, then `D'` also lies in `PP`. -/
def AcceptStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] [Fintype T.Y] (G : Game T) (N : NumsFR)
    (D D' : DB (Cell T) T.Val), Rules G N → D.Within D' →
    (G.Err D D' → G.system.sys.PP D') ∧ (G.Unsound D → G.system.sys.PP D')

/-- The statement ranges over all games `G` with finitely many hash inputs, values and streams, whose values form an
additive commutative group, and over all programs `P` with a finite type `W` and a starting state `ψ` of mass 1. It
assumes `Rules G N`, `N.Ok`, `G.Charges luck` and the caps `P.Caps q d h` on the program's calls. Under the quantum
bound `ObLift`, for all reals a, e > 0 the square of `yFR N q d h (P.lucky ψ luck) a e` bounds the chance of `G.Err`,
the event that a check accepts on the recorded calls while the extractor fails on the measured database. The same
square then bounds the chance of `G.Unsound`, the event that a check accepts a statement with no witness. If `q = 0`,
the chance of `G.Err` is at most `P.lucky ψ luck` + h^2 `N.r2` / 2, with no use of `ObLift`. -/
def RootObStmt : Prop :=
  ∀ (T : Sorts) (W : Type) [Fintype (Cell T)] [Fintype T.Val] [Fintype T.Y] [Fintype W]
    [AddCommGroup T.Val] (K : ℕ) (G : Game T) (N : NumsFR)
    (luck : DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val W K)
    (ψ : Reg (Cell T) T.Val W K → ℂ) (q d h : ℕ),
    Rules G N → N.Ok → G.Charges luck → P.Caps q d h → mass ψ = 1 →
    (ObLift → ∀ a e : ℝ, 0 < a → 0 < e →
      measured P ψ G.Err ≤ yFR N q d h (P.lucky ψ luck) a e ^ 2 ∧
      P.prob ψ G.Unsound ≤ yFR N q d h (P.lucky ψ luck) a e ^ 2) ∧
    (q = 0 → measured P ψ G.Err ≤ P.lucky ψ luck + h ^ 2 * N.r2 / 2)

end Aggregate.Iop.Compile
