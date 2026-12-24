import Aggregate.Outer.Statement.Opening
/-! # The opening of the outer proof reads committed words only at queried rows

This module models the opening of section 7.3 of specs/aggregate-proof-system.md as a check with committed trees,
where a committed word enters only through a read of named rows. `Iop` is such a check, and `FlatQ` adds the parsing
of clear items and the drawing of challenges from a round's stream. `levelsQ` writes the opening's levels in this
form, and `outerCheckQ` runs the first points and halves, then a given protocol `front` in the place of steps 3 to 6
of the outer verifier, then these levels. The statements say that `outerCheckQ` has the protocol tree of `outerCheck`
and commits its trees in order, and that the
run of a fair `FlatQ` follows its protocol tree. `OpenReadStmt` in WordReading.lean gives a fair, covering `FlatQ` for `outerCheckQ`
under hypotheses on the field, the sizes and `front`. One control stands here: a fair, covering and ordered check whose tree
is not `Doomed` accepts some run. The lemma `walk_local` in Outer/Proof/Opening/Local.lean shows that a run of a `FlatQ` depends on the words only at the places
it reads, each a tree number and a
row. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

/-- A check with committed trees numbered from 0, rows of type `Row` and outputs in `S`. `done o` ends with `o`, where
`none` refuses, `send M k` gets a clear message of type `M`, and `chal C μ k` draws a challenge from the distribution
`μ`. `commit i M k` commits the word of tree `i` and passes only a clear message of type `M` to `k`, and `read i t xs
k` passes the `t` rows of tree `i` at the indices `xs` to `k`. -/
inductive Iop (Row S : Type) : Type 1
  | done (o : Option S) : Iop Row S
  | send (M : Type) (k : M → Iop Row S) : Iop Row S
  | commit (i : ℕ) (M : Type) (k : M → Iop Row S) : Iop Row S
  | chal (C : Type) (μ : PMF C) (k : C → Iop Row S) : Iop Row S
  | read (i t : ℕ) (xs : Fin t → ℕ) (k : (Fin t → Row) → Iop Row S) : Iop Row S

namespace Iop
variable {Row S T : Type}

/-- The protocol tree of a check in which a commitment sends the whole word together with its clear message. `ws i x` is
row `x` of the word that tree `i` holds so far. A commitment to tree `i` replaces that word, and a read takes its rows
from `ws`. -/
def tree : Iop Row S → (ℕ → ℕ → Row) → Prot S
  | done o, _ => .done o
  | send M k, ws => .send M fun m => (k m).tree ws
  | commit i M k, ws => .send ((ℕ → Row) × M) fun m => (k m.2).tree (Function.update ws i m.1)
  | chal C μ k, ws => .chal C μ fun c => (k c).tree ws
  | read i _ xs k, ws => (k fun h => ws i (xs h)).tree ws

/-- Runs a protocol tree that reads no committed row, and then continues with `q` on its output. If the tree refuses, the
whole check refuses. -/
def after : Prot T → (T → Iop Row S) → Iop Row S
  | .done none, _ => done none
  | .done (some s), q => q s
  | .send M k, q => send M fun m => after (k m) q
  | .chal C μ k, q => chal C μ fun c => after (k c) q

/-- `Ordered n` holds when trees 0 to n - 1 are already committed, each further commitment is to the next tree number, and
each read is of a tree that is already committed. -/
def Ordered : Iop Row S → ℕ → Prop
  | done _, _ => True
  | send _ k, n => ∀ m, (k m).Ordered n
  | commit i _ k, n => i = n ∧ ∀ m, (k m).Ordered (n + 1)
  | chal _ _ k, n => ∀ c, (k c).Ordered n
  | read i _ _ k, n => i < n ∧ ∀ rows, (k rows).Ordered n

end Iop

/-- A check like `Iop`, with the same `done` and `read`, that also says how it reads each round. A round's message is a
sequence of clear items in `U`, and `send` and `commit` each parse the next item with `parse`. At `chal`, `take`
computes the draw from the round's stream, an element of `Y`. -/
inductive FlatQ (U Y Row S : Type) : Type 1
  | done (o : Option S) : FlatQ U Y Row S
  | send (M : Type) (parse : U → M) (k : M → FlatQ U Y Row S) : FlatQ U Y Row S
  | commit (i : ℕ) (M : Type) (parse : U → M) (k : M → FlatQ U Y Row S) : FlatQ U Y Row S
  | chal (C : Type) (μ : PMF C) (take : Y → C) (k : C → FlatQ U Y Row S) : FlatQ U Y Row S
  | read (i t : ℕ) (xs : Fin t → ℕ) (k : (Fin t → Row) → FlatQ U Y Row S) : FlatQ U Y Row S

namespace FlatQ
variable {U Y Row S : Type}

/-- The `Iop` that the check runs, with its parsing and drawing maps removed. -/
def iop : FlatQ U Y Row S → Iop Row S
  | done o => .done o
  | send M _ k => .send M fun m => (k m).iop
  | commit i M _ k => .commit i M fun m => (k m).iop
  | chal C μ _ k => .chal C μ fun c => (k c).iop
  | read i t xs k => .read i t xs fun rows => (k rows).iop

/-- At every draw, `take` maps the uniform distribution on streams to the challenge's distribution `μ`. Soundness needs no
more of the stream. -/
def Fair [Fintype Y] [Nonempty Y] : FlatQ U Y Row S → Prop
  | done _ => True
  | send _ _ k => ∀ m, (k m).Fair
  | commit _ _ _ k => ∀ m, (k m).Fair
  | chal _ μ take k => (PMF.uniformOfFintype Y).map take = μ ∧ ∀ c, (k c).Fair
  | read _ _ _ k => ∀ rows, (k rows).Fair

/-- Every clear message of a `send` or `commit` node is matched by some item: parsing that item leads to the same
remaining check, as an `Iop`, as the message does. The condition holds at every node of the check, after every
message, draw and read. -/
def Covers : FlatQ U Y Row S → Prop
  | done _ => True
  | send _ parse k => (∀ m, ∃ u, (k (parse u)).iop = (k m).iop) ∧ ∀ m, (k m).Covers
  | commit _ _ parse k => (∀ m, ∃ u, (k (parse u)).iop = (k m).iop) ∧ ∀ m, (k m).Covers
  | chal _ _ _ k => ∀ c, (k c).Covers
  | read _ _ _ k => ∀ rows, (k rows).Covers

/-- The check that is left after one round. It parses the items of the message `m` in order up to the first draw, takes
each row it reads from `ws`, and takes that draw from the stream `y`. A check that ends within the round refuses,
since a round past the end refuses. -/
def step (ws : ℕ → ℕ → Row) (y : Y) : FlatQ U Y Row S → (ℕ → U) → FlatQ U Y Row S
  | done _, _ => done none
  | send _ parse k, m => (k (parse (m 0))).step ws y fun i => m (i + 1)
  | commit _ _ parse k, m => (k (parse (m 0))).step ws y fun i => m (i + 1)
  | chal _ _ take k, _ => k (take y)
  | read i _ xs k, m => (k fun h => ws i (xs h)).step ws y m

/-- The verdict of the check on a last message `m`, with rows read from `ws`. A check that still has a draw left refuses. -/
def ends (ws : ℕ → ℕ → Row) : FlatQ U Y Row S → (ℕ → U) → Option S
  | done o, _ => o
  | send _ parse k, m => (k (parse (m 0))).ends ws fun i => m (i + 1)
  | commit _ _ parse k, m => (k (parse (m 0))).ends ws fun i => m (i + 1)
  | chal _ _ _ _, _ => none
  | read i _ xs k, m => (k fun h => ws i (xs h)).ends ws m

/-- The set of places that the check reads on the message `m` before its next draw. Each place is a pair of a tree number
and a row. -/
def reads (ws : ℕ → ℕ → Row) : FlatQ U Y Row S → (ℕ → U) → Set (ℕ × ℕ)
  | done _, _ => ∅
  | send _ parse k, m => (k (parse (m 0))).reads ws fun i => m (i + 1)
  | commit _ _ parse k, m => (k (parse (m 0))).reads ws fun i => m (i + 1)
  | chal _ _ _ _, _ => ∅
  | read i _ xs k, m => (Set.range fun h => (i, xs h)) ∪ (k fun h => ws i (xs h)).reads ws m

/-- The check that is left after the rounds `tr`, each a message paired with its stream, applied in order by `step`. -/
def walk (ws : ℕ → ℕ → Row) : List ((ℕ → U) × Y) → FlatQ U Y Row S → FlatQ U Y Row S
  | [], q => q
  | a :: tr, q => walk ws tr (q.step ws a.2 a.1)

/-- The set of places that the rounds `tr` and then the last message `m` read. It is the union of `reads` over each round
and over `m`. -/
def places (ws : ℕ → ℕ → Row) : List ((ℕ → U) × Y) → (ℕ → U) → FlatQ U Y Row S → Set (ℕ × ℕ)
  | [], m, q => q.reads ws m
  | a :: tr, m, q => q.reads ws a.1 ∪ places ws tr m (q.step ws a.2 a.1)

/-- The check `q` accepts the rounds `tr` and the last message `m` on the rows of `ws`. It does so when `ends` on `m`, for
the check left after walking `tr`, gives a verdict other than `none`. -/
def Accepts (ws : ℕ → ℕ → Row) (q : FlatQ U Y Row S) (tr : List ((ℕ → U) × Y)) (m : ℕ → U) : Prop :=
  ((q.walk ws tr).ends ws m).isSome

end FlatQ

variable {E : Type} [Field E] [Fintype E] {nz : ℕ}

/-- The levels of the opening from level `i` on, where tree `i` holds the word of level `i`, `before` variables remain,
`n` is `before - lv.k` and an empty list refuses. A level that is not the last folds, commits tree `i + 1` with `o` in
the clear, draws points and refuses unless `Distinct` holds, takes the halves, grinds for its queries and coins, reads
the queried rows of tree `i`, applies `merge` and `close`, adds to the claim each query's coin times the sum of
`above` and its row's fold, appends the queries to `out`, and goes on to level `i + 1` with `n` variables and the new
points and halves. The last level folds, takes `Go` in the clear, grinds, reads the queried rows of tree `i`, requires
each row's first element to equal the quotient by the first weight of the whole sum of `enc`, `above` and the other
weighted elements, and runs `final` after `merge` and `close`. -/
noncomputable def levelsQ (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ℕ → ℕ → List Lv → St E nz → Iop (ℕ → E) Unit
  | _, _, [], _ => .done none
  | i, before, [lv], st =>
      let n := before - lv.k
      .after (folds (lv.k - 1) st) fun st => .send ((ℕ → E) × (ℕ → E)) fun Go =>
      .after (ground lv.gq ((Fin lv.t → Fin (2 ^ (n + lv.rate))) × (Fin nz → E)) ret) fun d =>
      .read i lv.t (fun h => d.1 h) fun rows =>
      .after (check (∀ h, rows h 0 = (enc n Go.1 (cm (d.1 h)) + above n lv.k Go.2 (cm (d.1 h)) +
          ∑ j ∈ Ico 1 (2 ^ lv.k), cj lv.k st.cf (cm (d.1 h)) j * rows h j) /
            cj lv.k st.cf (cm (d.1 h)) 0) <|
        final om0 n Go.1 n ((st.merge d.2).close n lv.k Go.2)) fun u => .done (some u)
  | i, before, lv :: lv' :: rest, st =>
      let n := before - lv.k
      .after (folds (lv.k - 1) st) fun st => .commit (i + 1) (ℕ → E) fun o =>
      .after (draw (Fin nz → E × E) fun pt => check (Distinct pt) (ret pt)) fun pt =>
      .send (Fin nz → E × E) fun hv =>
      .after (ground lv.gq
        ((Fin lv.t → Fin (2 ^ (n + lv.rate))) × (Fin nz → E) × (Fin lv.t → E)) ret) fun d =>
      .read i lv.t (fun h => d.1 h) fun rows =>
      let s := (st.merge d.2.1).close n lv.k o
      levelsQ cm om0 (i + 1) n (lv' :: rest) { s with
        claim := s.claim + ∑ h, d.2.2 h * (above n lv.k o (cm (d.1 h)) +
          ∑ j ∈ range (2 ^ lv.k), cj lv.k st.cf (cm (d.1 h)) j * rows h j)
        out := s.out ++ List.ofFn fun h => (n, d.2.2 h, cm (d.1 h))
        pt := pt
        hv := hv }

/-- The opening of section 7.3 of specs/aggregate-proof-system.md with `front` inside it, written as an `Iop` after the
first message has committed level 0's word as tree 0. It draws `nz` points, refuses unless `Distinct` holds, takes the
halves and runs `front`, whose output `o` holds a claim and a table of weights in `E`. It then runs `levelsQ` on
`kd.levels` from level 0 with `kd.mu` variables, the claim `o.1`, and the weight at `p` equal to the sum over `y` <
2^`kd.mu` of `eqv kd.mu p y` times `o.2 y`. -/
noncomputable def outerCheckQ (nz : ℕ) (cm : ℕ → E) (kd : Kind) (front : Prot (E × (ℕ → E))) :
    Iop (ℕ → E) Unit :=
  .after (draw (Fin nz → E × E) fun pt => check (Distinct pt) (ret pt)) fun pt =>
  .send (Fin nz → E × E) fun hv => .after front fun o =>
  levelsQ cm (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels
    (⟨o.1, [], [], [], [], pt, hv, pt, 0⟩ : St E nz)

/-- Claims that for every field `E` and all parameters, the tree of `outerCheckQ` under words `ws` equals `outerCheck` run
on the word `ws 0` of level 0, whatever `ws` holds for later trees. It also claims that `outerCheckQ` is `Ordered`
from 1. So with tree 0 already committed, each later commitment is the next tree, and each read is of a tree that is
already committed. -/
def OpenTreeStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] (nz : ℕ) (cm : ℕ → E) (kd : Kind)
    (front : Prot (E × (ℕ → E))),
    (∀ ws, (outerCheckQ nz cm kd front).tree ws = outerCheck nz cm kd front (ws 0)) ∧
      (outerCheckQ nz cm kd front).Ordered 1

/-- Claims that for a `Fair` check `q`, words `ws` and a message `m`, the tree of `q` reaches through messages alone one
of two nodes. The first is the leaf given by `ends`, and then every `step` refuses. The second is a draw whose
distribution is the image of the uniform stream under `take`, and then `ends` is `none` and each `step` has the child
at the drawn value as its tree. Each `step` is again `Fair`. If the tree is `Doomed` with error `κ` for a predicate
`R`, then the stream leaves the next tree not doomed with chance at most `κ`, and no verdict that `ends` gives
satisfies `R`. -/
def WalkStmt : Prop :=
  ∀ (U Y Row S : Type) [Fintype Y] [Nonempty Y] (q : FlatQ U Y Row S) (ws : ℕ → ℕ → Row)
    (m : ℕ → U), q.Fair →
    ((Sends (q.iop.tree ws) (.done (q.ends ws m)) ∧ ∀ y, q.step ws y m = .done none) ∨
      ∃ (C : Type) (μ : PMF C) (k : C → Prot S) (take : Y → C),
        Sends (q.iop.tree ws) (.chal C μ k) ∧ (PMF.uniformOfFintype Y).map take = μ ∧
        q.ends ws m = none ∧ ∀ y, (q.step ws y m).iop.tree ws = k (take y)) ∧
    (∀ y, (q.step ws y m).Fair) ∧
    ∀ (κ : ENNReal) (R : S → Prop), Doomed κ R (q.iop.tree ws) →
      Pr (PMF.uniformOfFintype Y) {y | ¬ Doomed κ R ((q.step ws y m).iop.tree ws)} ≤ κ ∧
        ∀ s, q.ends ws m = some s → ¬ R s

/-- The count of variables left after the last level. It starts from `before` and subtracts each level's `k` in turn, with
subtraction truncated at zero. -/
def lastVars (before : ℕ) (ls : List Lv) : ℕ := ls.foldl (fun n l => n - l.k) before

/-- A control against a check that accepts nothing. Take a `Fair`, `Covers` and `Ordered` check from `n` committed trees,
and suppose its tree is not `Doomed` for the trivial predicate. Then some words `ws'` that agree with `ws` on trees 0
to n - 1, some rounds `tr` and some last message `m` make the check accept. -/
def FlatQAcceptsStmt : Prop :=
  ∀ (U Y Row : Type) [Nonempty U] [Fintype Y] [Nonempty Y] (q : FlatQ U Y Row Unit) (n : ℕ)
    (ws : ℕ → ℕ → Row) (δ : ENNReal), q.Fair → q.Covers → q.iop.Ordered n →
    ¬ Doomed δ (fun _ => True) (q.iop.tree ws) →
    ∃ ws' tr m, (∀ i < n, ws' i = ws i) ∧ q.Accepts ws' tr m

end Aggregate.Iop
