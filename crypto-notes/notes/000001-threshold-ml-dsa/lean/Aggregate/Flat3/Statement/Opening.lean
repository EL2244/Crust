import Aggregate.Inner.Proof.Verifier.Mass
import Aggregate.Inner.Statement.Opening
import Aggregate.Outer.Statement.WordReading
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Open

/-!
# The flat form's opening at category 3: one table, uniform positions

The table of slots is committed as one word, which has index 0 here and is hashed as tree 1. The one claim on its bits goes through the ring switch and
the column rounds to a claim on the table's words. Each level then folds the table, commits the result as the next
tree, and queries the tree before it at uniform positions; the last level sends the folded table in the clear.
-/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.WordReading

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]

/-! ## The listing -/

/-- Rounds that bind the positions `low + m - 1` down to `low`: the coefficients of degree 0 and 2, then one draw. -/
def bind [Fintype E] (low : ℕ) : ℕ → E → (ℕ → E) → Prot (E × (ℕ → E))
  | 0, h, pt => ret (h, pt)
  | m + 1, h, pt => send (E × E) fun c => draw E fun y =>
      bind low m (c.1 + y * (h + c.2 + y * c.2)) (Function.update pt (low + m) y)

/-- The weight of the rows that the queries `xs` read, and their claim. Query `i` of `t` weighs `gq^(t + 1 - i)`. -/
def rowsTerm (cm : ℕ → K) (n t : ℕ) (xs : Fin t → ℕ) (gq : E) (r : ℕ → E) : E :=
  ∑ i : Fin t, gq ^ (t + 1 - i) * ∏ b ∈ range n, (1 + r b + r b * algebraMap K E (cm (xs i >>> b)))
@[inherit_doc rowsTerm]
def rowsClaim (t : ℕ) (fold : (ℕ → E) → E) (rows : Fin t → ℕ → E) (gq : E) : E :=
  ∑ i : Fin t, gq ^ (t + 1 - i) * fold (rows i)

/-- What a boundary knows of the word it queries: the claim `h`, the weight `w` as a function of the positions still to
be bound, how a row folds to one value, and the word's code. -/
structure Word' (E : Type) where
  h : E
  w : (ℕ → E) → E
  fold : (ℕ → E) → E
  code : Code

variable [Fintype E] (cm : ℕ → K)

/-- The boundaries from the one that queries tree `i`. A level commits the next tree, draws the outside point `zd` and
reads the value `vd` there; then the nonce, the positions and `gq` in one run; then the rows, and the fold rounds. The
last boundary reads the folded table `fin` in the clear, binds all its positions, and requires `fin~(pt) ≠ 0` and
`(sum of weights) fin~(pt) = h`. Every challenge of these rounds must be other than 0. -/
def boundaries : ℕ → List ℕ → List Level → Word' E → Iop (ℕ → E) Unit
  | i, g :: _, [], R =>
    let n := R.code.n
    .send (Fin (2 ^ n) → E) fun fin =>
    .after (ground g ((Fin R.code.queries → Fin (2 ^ (n + R.code.rate))) × E) ret) fun d =>
    .read i R.code.queries (fun q => d.1 q) fun rows =>
    .after (bind 0 n (R.h + rowsClaim R.code.queries R.fold rows d.2) 0) fun o =>
    .after (check ((∀ b < n, o.2 b ≠ 0) ∧ Open.ext n (pt0 fin) o.2 ≠ 0 ∧
      (R.w o.2 + rowsTerm cm n R.code.queries (fun q => d.1 q) d.2 o.2) * Open.ext n (pt0 fin) o.2 = o.1) (ret ()))
      fun u => .done (some u)
  | i, g :: gs, lv :: rest, R =>
    let n := R.code.n
    let size := n - lv.fold
    .commit (i + 1) Unit fun _ =>
    .after (draw E ret) fun zd => .send E fun vd =>
    .after (ground g ((Fin R.code.queries → Fin (2 ^ (n + R.code.rate))) × E) ret) fun d =>
    .read i R.code.queries (fun q => d.1 q) fun rows =>
    .after (bind size lv.fold (R.h + d.2 * vd + rowsClaim R.code.queries R.fold rows d.2) 0) fun o =>
    .after (check (∀ b, size ≤ b → b < n → o.2 b ≠ 0) (ret ())) fun _ =>
    boundaries (i + 1) gs rest
      ⟨o.1, fun r => R.w (Open.mix size r o.2) + rowsTerm cm n R.code.queries (fun q => d.1 q) d.2 (Open.mix size r o.2) +
          oodTerm n zd d.2 (Open.mix size r o.2),
        fun row => Open.ext lv.fold (fun j => row j) (drop size o.2), lv.code n⟩
  | _, [], _, _ => .done none

/-- The opening of the table's one claim `c`. The table has `2^kappa` columns of `2^logMsg` words, of which `ids` are
committed. The prover sends the 64 slices of the bits at the claim's row and column point. Two draws `ch` make the ring
switch's claim on the words, and `kappa` rounds bind the columns. -/
def openingOf (β : Module.Basis (Fin 64) (ZMod 2) K) (g : Inner.Group) (q mp : ℕ) (ids : Finset ℕ) (levels : List Level)
    (pows : List ℕ) (c : PointClaim E) : Iop (ℕ → E) Unit :=
  .send (Fin 64 → E) fun sl =>
  .after (check (∑ b : Fin 64, eqv 6 c.pbit b * sl b = c.val) (draw (E × E) ret)) fun ch =>
  .after (bind g.logMsg g.kappa (ringClaim β ch sl) 0) fun o =>
  boundaries cm 0 pows levels ⟨o.1,
    fun r => ringWeight (g.logMsg + g.kappa) ch (Open.mix g.logMsg c.prow fun b => c.pcol (b - g.logMsg))
      (Open.mix g.logMsg r o.2),
    fun row => ∑ col ∈ ids, eqv g.kappa (drop g.logMsg o.2) col * row col, ⟨g.logMsg, g.rate, q, g.agree, mp⟩⟩

/-! ## Its steps -/

variable (el : Decode E) (lst : ∀ n, Decode (Fin n → E)) (root : Decode Unit)

/-- The steps of `bind`. -/
def bindSteps (m : ℕ) : List Step := (List.range m).flatMap fun _ => [.msg (el.pair el), .draw el]
/-- The steps of the boundaries. -/
def boundarySteps : List Level → Code → List Step
  | [], c => .msg (lst (2 ^ c.n)) :: .draw (Decode.word.pair ((Decode.rows c.queries (c.n + c.rate)).pair el)) ::
      bindSteps el c.n
  | lv :: rest, c => .msg root :: .draw el :: .msg el ::
      .draw (Decode.word.pair ((Decode.rows c.queries (c.n + c.rate)).pair el)) :: bindSteps el lv.fold ++
      boundarySteps rest (lv.code c.n)
/-- The steps of the opening. -/
def openingSteps (g : Inner.Group) (q mp : ℕ) (levels : List Level) : List Step :=
  .msg (lst 64) :: .draw (el.pair el) :: bindSteps el g.kappa ++
    boundarySteps el lst root levels ⟨g.logMsg, g.rate, q, g.agree, mp⟩

/-! ## Its lines -/

/-- The tests and lines of the boundaries, for a running code `c`: the queries and `gq` after the nonce, the outside
point, the fold rounds and the last rounds. `Ok` is read with no queries, since positions are uniform here. -/
def BoundariesOk (Q : ℕ) (κ : ℚ) : List ℕ → List Level → Code → Prop
  | [g], [], c => g ≤ 56 ∧ (c.miss + (c.queries + 1 : ℕ) / Q) / 2 ^ g ≤ κ ∧ 2 / (Q : ℚ) ≤ κ ∧
      c.n + c.rate ≤ 32
  | g :: gs, lv :: rest, c =>
    let c' := lv.code (c.n)
    g ≤ 56 ∧ 1 ≤ lv.fold ∧ lv.fold ≤ c.n ∧ c.n + c.rate ≤ 32 ∧ Code.Ok { c' with queries := 0 } ∧
      (c'.L ^ 2 * 2 ^ (c.n - 1) : ℕ) / (Q : ℚ) ≤ κ ∧ (c.miss + (c'.L * (c.queries + 1) : ℕ) / Q) / 2 ^ g ≤ κ ∧
      c'.fold Q ≤ κ ∧ BoundariesOk Q κ gs rest c'
  | _, _, _ => False

/-- The tests and lines of the opening: the ring switch, the column rounds and the boundaries. -/
def OpeningOk (Q : ℕ) (κ : ℚ) (g : Inner.Group) (q mp : ℕ) (ids : Finset ℕ) (levels : List Level) (pows : List ℕ) : Prop :=
  ids ⊆ range (2 ^ g.kappa) ∧ 1 ≤ g.kappa ∧ Code.Ok ⟨g.logMsg, g.rate, 0, g.agree, mp⟩ ∧
    ((2 ^ 32 + 2 ^ 31) * (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).L : ℕ) / (Q : ℚ) ≤ κ ∧
    (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).fold Q ≤ κ ∧
    BoundariesOk Q κ pows levels ⟨g.logMsg, g.rate, q, g.agree, mp⟩

/-! ## The statement -/

/-- **The opening is sound:** if the claim is false on each table of the list, each round leaves doom with `κ` at most,
and a doomed end refuses. The committed word is `f`, and later trees are whatever the prover sends. -/
def OpenSound : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (g : Inner.Group) (q mp : ℕ) (ids : Finset ℕ) (levels : List Level)
    (pows : List ℕ) (κ : ℚ) (f : Tab K) (c : PointClaim E) (ws : ℕ → ℕ → ℕ → E),
    Cantor cm → OpeningOk (Fintype.card E) κ g q mp ids levels pows →
    (∀ x, ∀ j ∈ ids, ws 0 x j = algebraMap K E (f x j)) →
    (∀ a ∈ listAt cm g ids f, ¬ c.Holds β g a) →
    Doomed (ENNReal.ofReal κ) (fun _ => True) ((openingOf cm β g q mp ids levels pows c).tree ws)

end Aggregate.Flat3
