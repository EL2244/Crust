import Aggregate.Outer.Statement.Oracle
import Aggregate.Outer.Statement.Queries
/-! # Inner proofs in the extraction game, for checks that read named rows

This module builds the inner proofs of an extraction game from a check that commits trees and reads named rows of
them. Shapes of trees, their positions and their caps fix the labels and lengths of the hash inputs. Tree 0 is the
table committed under `com`, tree 1 is the second committed tree, and message 0 holds both caps. This models the start
of an inner proof (section 4 of specs/aggregate-inner-proof.md), which absorbs `com` and the cap of the first oracle
before any challenge. The statement `WalkRulesStmt` claims that such a reading yields a game that meets `Rules`, when
the error `κ` is nonnegative, the hash meets `Uniform` and the reading meets `Ok`. -/
open Compressed

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.WalkGame

open Aggregate.Iop.Oracle

variable {T : Sorts} {U Y S : Type}

/-- The shape of one committed tree. `round` is the round whose message holds its cap, `first` is the cap's first entry
among the caps of that message, and the cap has 2^`capLog` entries. `steps` lists, from the cap down, the base-2
logarithms of the child counts at each step, `leafLab` and `nodeLab` label rows and nodes, and `rowLen` is the number
of words in a row. -/
structure Shape (T : Sorts) where
  (round first capLog : ℕ)
  steps : List ℕ
  (leafLab nodeLab : T.Lab)
  rowLen : ℕ

/-- Locates a position among the trees `ts` and returns its tree's number, the steps left below it and its index at its
height, or nothing. A cap entry belongs to the first tree in `ts` whose round is the cap's round and whose cap range
contains the entry, and its index is its offset from `first`. Child `k` of a node with 2^a children exists only if `k`
is below 2^a, and its index is 2^a times the node's index plus `k`. -/
def locate (ts : List (Shape T)) : Pos → Option (ℕ × List ℕ × ℕ)
  | .cap r e => (ts.zipIdx.find? fun x =>
      x.1.round = r ∧ x.1.first ≤ e ∧ e < x.1.first + 2 ^ x.1.capLog).map fun x =>
      (x.2, x.1.steps, e - x.1.first)
  | .kid p k => (locate ts p).bind fun x => match x.2.1 with
    | [] => none
    | a :: rest => if k < 2 ^ a then some (x.1, rest, 2 ^ a * x.2.2 + k) else none

/-- Gives the label and input length of the hash call at a position, or nothing if `locate` places the position in no tree
of `ts`. A row, with no steps left below it, has label `leafLab` and `rowLen` words. A node with 2^a children has
label `nodeLab` and `hw` times 2^a words, one digest of `hw` words per child. -/
def shapeAt (hw : ℕ) (ts : List (Shape T)) (p : Pos) : Option (T.Lab × ℕ) :=
  (locate ts p).bind fun x => ts[x.1]?.map fun t => match x.2.1 with
    | [] => (t.leafLab, t.rowLen)
    | a :: _ => (t.nodeLab, hw * 2 ^ a)

/-- Counts the positions of a tree from a height with 2^`c` positions down to its rows, where each step multiplies the
count by 2^a. -/
def places : ℕ → List ℕ → ℕ
  | c, [] => 2 ^ c
  | c, a :: rest => 2 ^ c + places (c + a) rest

/-- Counts the entries of all caps in the message of round `r`: the sum of 2^`capLog` over the trees committed in that
round. -/
def entries (ts : List (Shape T)) (r : ℕ) : ℕ :=
  ((ts.filter fun t => t.round = r).map fun t => 2 ^ t.capLog).sum

/-- Says that, from round `r` on, the check commits each tree `j` in the round that `ts` names for it. A challenge
advances the round by one, and sends and reads keep it. -/
def Timed {Row : Type} (ts : List (Shape T)) : Iop Row S → ℕ → Prop
  | .done _, _ => True
  | .send _ k, r => ∀ m, Timed ts (k m) r
  | .commit j _ k, r => (∃ t ∈ ts[j]?, t.round = r) ∧ ∀ m, Timed ts (k m) r
  | .chal _ _ k, r => ∀ x, Timed ts (k x) (r + 1)
  | .read _ _ _ k, r => ∀ rows, Timed ts (k rows) r

/-- The data that turn a check into the inner proofs of a game. `admits` selects the starting inputs of the hash that
belong to an inner proof, `weight`, `room` and `rounds` give its counts, `dg` the digest that names its message list,
`trees` its tree shapes and `q` its check on a message list; `items` and `stream` turn a message and a hash value into
the check's inputs and challenges, and `caps` lists the cap digests in a round's message. `good` says the claims left
are true, `derived` reads the rows of tree 0, `found` reads the rows of trees 0 and 1 and the message list, `holds`
reads the rows of tree 0 and the message list, `fill` replaces a row that no input resolves, and `hw` is the number of
words in a digest. -/
structure Reading (T : Sorts) (U Y S : Type) where
  admits : Start T → Prop
  (weight room rounds : Start T → ℕ)
  dg : Start T → T.Dig
  trees : Start T → List (Shape T)
  q : Start T → List T.Txt → FlatQ U Y T.Ws S
  items : T.Msg → ℕ → U
  stream : T.Val → Y
  caps : Start T → ℕ → T.Msg → List T.Dig
  good : Start T → S → Prop
  derived : Start T → (ℕ → T.Ws) → Prop
  found : Start T → (ℕ → T.Ws) → (ℕ → T.Ws) → List T.Txt → Prop
  holds : Start T → (ℕ → T.Ws) → List T.Txt → Prop
  fill : T.Ws
  hw : ℕ

/-- The message in the last input of a chain. -/
def lastMsg : Chain T → T.Msg
  | .first st => st.msg
  | .next _ _ m => m

/-- The message list that the digest of an inner proof defines, chosen from the lists that the view allows, or the empty
list if there is none. Outside a clash there is at most one. -/
noncomputable def msgList (v : View T) : List T.Txt :=
  if h : (v.msgLists 0).Nonempty then h.some else []

namespace Reading
variable (c : Reading T U Y S) (κ : ℚ)

/-- Row `x` of tree `j`, where `w p` holds the inputs known at position `p`. It is some input known at a position that
locates to that row, or `fill` if there is none. -/
noncomputable def rows (st : Start T) (w : Pos → Set T.Ws) (j x : ℕ) : T.Ws :=
  if h : ∃ ws p, locate (c.trees st) p = some (j, [], x) ∧ ws ∈ w p then h.choose else c.fill

/-- The rounds before the chain's last input, each as the pair of the check's inputs from its message and the stream of
its hash value. The list `vals` holds the values of the earlier inputs, newest first, and an input with no value adds
no round. -/
def past : Chain T → List (Option T.Val) → List ((ℕ → U) × Y)
  | .first _, _ => []
  | .next ch _ _, vals => past ch vals.tail ++
      (vals.headD none).toList.map fun u => (c.items (lastMsg ch), c.stream u)

/-- The check that remains after the past rounds, run on the message list that the digest defines and on the rows that the
view knows. -/
noncomputable def left (v : View T) : FlatQ U Y T.Ws S :=
  (c.q v.chain.start (msgList v)).walk (c.rows v.chain.start v.words) (c.past v.chain v.vals)

/-- Says that the tree of the check `q`, evaluated on the rows that the view knows, is doomed with bound `κ` against the
predicate `good` of the starting input. -/
def Lost (v : View T) (q : FlatQ U Y T.Ws S) : Prop :=
  Doomed (ENNReal.ofReal κ) (c.good v.chain.start) (q.iop.tree (c.rows v.chain.start v.words))

/-- The game `G` with its inner proofs taken from this reading: only an admitted starting input runs (in rounds below
`rounds`) or has room, shapes, caps and committed positions (those of tree 0). The fields `before` and `after` say
that the remaining check is doomed at the error `κ` of `line` before and after a draw, and `ext` applies `found` to
the rows of trees 0 and 1 and the message list. A run accepts if, for some final words, the check on the first named
message list and the opened rows reads only opened rows and ends with claims that `good` accepts. -/
noncomputable def game (G : Game T) : Game T :=
  { G with
    inner := c.admits
    weight := c.weight
    room := fun st => if c.admits st then c.room st else 0
    msgPtrs := fun st => [c.dg st]
    shape := fun st p => if c.admits st then shapeAt c.hw (c.trees st) p else none
    caps := fun ch => if c.admits ch.start then
      (c.caps ch.start ch.round (lastMsg ch)).take (entries (c.trees ch.start) ch.round) else []
    isCom := fun st p => c.admits st ∧ ∃ rest x, locate (c.trees st) p = some (0, rest, x)
    derived := fun st com => c.derived st (c.rows st (fun p => {com p}) 0)
    runs := fun ch => c.admits ch.start ∧ ch.round < c.rounds ch.start
    before := fun v => c.Lost κ v (c.left v)
    after := fun v u => c.Lost κ v ((c.left v).step (c.rows v.chain.start v.words) (c.stream u)
      (c.items (lastMsg v.chain)))
    ext := fun v => c.found v.chain.start (c.rows v.chain.start v.words 0)
      (c.rows v.chain.start v.words 1) (msgList v)
    line := fun _ => κ
    accepts := fun r vals u =>
      let ws := c.rows r.chain.start fun p => {w | r.opened p = some w}
      let tr := c.past r.chain vals ++ [(c.items (lastMsg r.chain), c.stream u)]
      let q := c.q r.chain.start (r.named.headD [])
      ∃ m out, (q.walk ws tr).ends ws m = some out ∧ c.good r.chain.start out ∧
        ∀ a ∈ q.places ws tr m, ∃ p, locate (c.trees r.chain.start) p = some (a.1, [], a.2) ∧
          r.opened p ≠ none
    holds := fun st com l => c.holds st (c.rows st (fun p => {com p}) 0) (l.headD []) }

/-- The conditions that each admitted start cell must meet. Trees 0 and 1 exist and are committed in round 0, the rounds,
tree positions and cap entries per round stay within the bounds `N.R`, `N.n0` and `N.β`, no tree uses the label of
message lists, and message lists within `room` with equal codes are equal. For every message list, the check is fair,
ordered, and commits each tree in its round, and `found` implies `holds`. On a fit message list with derived rows of
tree 0, the check's tree is doomed at error `N.κ` whenever the extractor fails. -/
def Ok [Fintype Y] [Nonempty Y] (G : Game T) (N : Nums) : Prop :=
  ∀ st, c.admits st →
    (∀ j < 2, ∃ t ∈ (c.trees st)[j]?, t.round = 0) ∧ c.rounds st ≤ N.R ∧
    ((c.trees st).map fun t => places t.capLog t.steps).sum ≤ N.n0 ∧
    (∀ r, entries (c.trees st) r ≤ N.β) ∧
    (∀ t ∈ c.trees st, t.leafLab ≠ G.msgLab ∧ t.nodeLab ≠ G.msgLab) ∧
    (∀ ρ ρ', ρ.length ≤ c.room st → ρ'.length ≤ c.room st → G.code ρ = G.code ρ' → ρ = ρ') ∧
    ∀ ρ, (c.q st ρ).Fair ∧ (c.q st ρ).iop.Ordered 2 ∧ Timed (c.trees st) (c.q st ρ).iop 0 ∧
      (∀ c₀ c₁, c.found st c₀ c₁ ρ → c.holds st c₀ ρ) ∧
      ∀ ws, (c.game N.κ G).Fit st ρ → c.derived st (ws 0) → ¬ c.found st (ws 0) (ws 1) ρ →
        Doomed (ENNReal.ofReal N.κ) (c.good st) ((c.q st ρ).iop.tree ws)

end Reading

/-- Says that each digest value has chance at most `N.r2` and each chaining value chance at most `N.cc` under the hash,
and that `stream` maps a uniform hash value to a uniform element of `Y`. It also requires every node to hold at most
`N.β` child digests. -/
def Uniform [Fintype T.Val] [Fintype Y] (G : Game T) (stream : T.Val → Y) (N : Nums) : Prop :=
  (∀ d, chance {u | G.dig u = d} ≤ N.r2) ∧ (∀ k, chance {u | G.cv u = k} ≤ N.cc) ∧
    (∀ y, chance {u | stream u = y} = 1 / Fintype.card Y) ∧ ∀ ws, (G.kids ws).length ≤ N.β

/-- The claim that inner proofs built from a check that reads named rows meet all the rules of an extraction game. It
takes any sorts `T`, types `U`, `Y`, `S` with finite values and a finite nonempty stream type, a reading `c`, a base
game `G` and bounds `N`, with `0 ≤ N.κ`. It assumes that `Uniform G c.stream N` and `c.Ok G N` hold. It concludes that
`Rules (c.game N.κ G) N` holds. -/
def WalkRulesStmt : Prop :=
  ∀ (T : Sorts) (U Y S : Type) [Fintype T.Val] [Fintype Y] [Nonempty Y] (c : Reading T U Y S)
    (G : Game T) (N : Nums), 0 ≤ N.κ → Uniform G c.stream N → c.Ok G N → Rules (c.game N.κ G) N

end Aggregate.Iop.WalkGame
