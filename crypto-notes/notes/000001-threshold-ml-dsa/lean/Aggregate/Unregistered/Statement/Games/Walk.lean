import Aggregate.Inner.Statement.WalkGame
import Aggregate.Unregistered.Statement.KeyTable.Define
/-! # Inner proofs on lists of records, as a game on the inner hash

This module adapts the game for inner proofs to the form for unregistered keys. The check, the extractor's success and
the relation read a list of entries in place of a message list, and each entry is a key's words with its pair (kd,
mu), as in section 3 of specs/unregistered-keys.md. The module builds a game from any check that reads
committed rows by position, and it lists the conditions that such a check must meet. It then states that these
conditions give the rules `RulesK`. Trees, positions, rows and rounds keep their meaning from the game for message
lists. -/

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK ViewK RulesK)

namespace Aggregate.Iop.WalkGame.Any

open Aggregate.Iop.Oracle

variable {T : Sorts} {U Y S : Type}

/-- The data that describe the inner proofs of a game. `frame` holds the reading for message lists, which supplies trees,
rows, rounds, messages and challenges, and whose weight stands for s - 16 and whose `room` stands for Hmax. `q st L`
is the check for the start `st` on the list `L`, `found` says that the extractor succeeds on the rows of trees 0 and 1
and a list, and `holds` is the relation on the rows of tree 0 and a list. -/
structure Reading (T : Sorts) (U Y S : Type) where
  frame : WalkGame.Reading T U Y S
  q : Start T → List (Entry T) → FlatQ U Y T.Ws S
  found : Start T → (ℕ → T.Ws) → (ℕ → T.Ws) → List (Entry T) → Prop
  holds : Start T → (ℕ → T.Ws) → List (Entry T) → Prop

/-- The list of entries that the view `v` defines for the list hash md of an inner proof. It is an arbitrary element of
`v.lists 0`, or the empty list if that set is empty. -/
noncomputable def list (v : ViewK T) : List (Entry T) :=
  if h : (v.lists 0).Nonempty then h.some else []

namespace Reading
variable (c : Reading T U Y S) (κ : ℚ)

/-- The check that remains after the rounds before the last hash input of the chain. It starts from `c.q` on the start of
the chain and on `list v`. It walks the past messages and challenges on the rows that `v.words` define. -/
noncomputable def left (v : ViewK T) : FlatQ U Y T.Ws S :=
  (c.q v.chain.start (list v)).walk (c.frame.rows v.chain.start v.words) (c.frame.past v.chain v.vals)

/-- The tree of the check `q`, taken on the rows that `v.words` define, is `Doomed` at the error bound `κ`. The outputs
that count as accepted are those of `c.frame.good` at the start of the chain. -/
def Lost (v : ViewK T) (q : FlatQ U Y T.Ws S) : Prop :=
  Doomed (ENNReal.ofReal κ) (c.frame.good v.chain.start) (q.iop.tree (c.frame.rows v.chain.start v.words))

/-- The game `G` with its frame replaced by `c.frame.game κ G.frame`, where `before` and `after` say that the remaining
check is `Lost` before and after the last message and its challenge, and `ext` is `found` on the rows of trees 0 and 1
and on `list v`. A run is accepted if the check on its first named list (empty if none), walked on the opened rows
through the last challenge, ends on some final message with a good output, and each place that it reads lies at an
opened position. `holds` applies `c.holds` to the rows of tree 0 that `com` gives and to the first list (empty if
none). -/
noncomputable def game (G : GameK T) : GameK T :=
  { G with
    frame := c.frame.game κ G.frame
    before := fun v => c.Lost κ v (c.left v)
    after := fun v u => c.Lost κ v ((c.left v).step (c.frame.rows v.chain.start v.words) (c.frame.stream u)
      (c.frame.items (lastMsg v.chain)))
    ext := fun v => c.found v.chain.start (c.frame.rows v.chain.start v.words 0)
      (c.frame.rows v.chain.start v.words 1) (list v)
    accepts := fun r vals u =>
      let ws := c.frame.rows r.chain.start fun p => {w | r.opened p = some w}
      let tr := c.frame.past r.chain vals ++ [(c.frame.items (lastMsg r.chain), c.frame.stream u)]
      let q := c.q r.chain.start (r.named.headD [])
      ∃ m out, (q.walk ws tr).ends ws m = some out ∧ c.frame.good r.chain.start out ∧
        ∀ a ∈ q.places ws tr m, ∃ p, locate (c.frame.trees r.chain.start) p = some (a.1, [], a.2) ∧
          r.opened p ≠ none
    holds := fun st com l => c.holds st (c.frame.rows st (fun p => {com p}) 0) (l.headD []) }

/-- The conditions on the inner proofs: the labels of keys and of lists differ, and `G.frame.code` is injective on lists
of at most `W` pairs. All other conditions concern only a start `st` with `c.frame.admits st`: trees 0 and 1 exist and
belong to round 0, and no tree uses the label of lists or of keys for its rows or nodes. For such a start the rounds
number at most `N.R`, the places of its trees sum to at most `N.n0`, the `entries` of each round are at most `N.β`,
and `room` is at most `W`. For such a start and every list `L`, the check is `Fair`, `Ordered 2` and `Timed` for these
trees, and `found` implies `holds`. On any rows `ws`, the tree of this check is `Doomed` at `N.κ` if the pairs of `L`
are `Fit`, each entry holds a key, the rows of tree 0 are `derived` and `found` fails. -/
def Ok [Fintype Y] [Nonempty Y] (G : GameK T) (N : Nums) (W : ℕ) : Prop :=
  G.keyLab ≠ G.frame.msgLab ∧
  (∀ ρ ρ', ρ.length ≤ W → ρ'.length ≤ W → G.frame.code ρ = G.frame.code ρ' → ρ = ρ') ∧
  ∀ st, c.frame.admits st →
    (∀ j < 2, ∃ t ∈ (c.frame.trees st)[j]?, t.round = 0) ∧ c.frame.rounds st ≤ N.R ∧
    ((c.frame.trees st).map fun t => places t.capLog t.steps).sum ≤ N.n0 ∧
    (∀ r, entries (c.frame.trees st) r ≤ N.β) ∧ c.frame.room st ≤ W ∧
    (∀ t ∈ c.frame.trees st, ∀ lab ∈ [t.leafLab, t.nodeLab], lab ≠ G.frame.msgLab ∧ lab ≠ G.keyLab) ∧
    ∀ L, (c.q st L).Fair ∧ (c.q st L).iop.Ordered 2 ∧ Timed (c.frame.trees st) (c.q st L).iop 0 ∧
      (∀ c₀ c₁, c.found st c₀ c₁ L → c.holds st c₀ L) ∧
      ∀ ws, (c.game N.κ G).frame.Fit st (L.map Prod.snd) → (∀ x ∈ L, G.isKey x.1) → c.frame.derived st (ws 0) →
        ¬ c.found st (ws 0) (ws 1) L → Doomed (ENNReal.ofReal N.κ) (c.frame.good st) ((c.q st L).iop.tree ws)

end Reading

/-- The claim covers every reading `c`, game `G`, numbers `N` and bound `W`, with finite hash values and a finite
non-empty type `Y`. It assumes 0 ≤ `N.κ`, that `Uniform` holds for the map `c.frame.stream` from hash values to
challenges, and `c.Ok G N W`. Then the game `c.game N.κ G` meets `RulesK` for `N` and `W`. Also, each start of an
inner proof in this game has `room` at most `W`. -/
def WalkRulesStmt : Prop :=
  ∀ (T : Sorts) (U Y S : Type) [Fintype T.Val] [Fintype Y] [Nonempty Y] (c : Reading T U Y S)
    (G : GameK T) (N : Nums) (W : ℕ), 0 ≤ N.κ → Uniform G.frame c.frame.stream N → c.Ok G N W →
    RulesK (c.game N.κ G) N W ∧ ∀ st, (c.game N.κ G).frame.inner st → (c.game N.κ G).frame.room st ≤ W

end Aggregate.Iop.WalkGame.Any
