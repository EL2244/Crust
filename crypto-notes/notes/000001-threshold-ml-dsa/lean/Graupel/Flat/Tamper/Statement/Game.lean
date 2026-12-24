import Graupel.Flat.Statement.Reductions.Outer
import Graupel.Statement.Tamper.Game
/-! # Flat Graupel after a tampered key generation: the game

The change and the test on errors are those of the base form (Graupel.Statement.Tamper.Game), with the limits that are
listed there. The adversary sees the dealer's table and the states of the corrupt parties. It may then change the dealt
values once, before any honest step. It adds values to the halves c0, moves the seed values, moves Γ by norm at most
11,900, moves the honest shares or names them whole, and picks the handle and the keys of pairs with a corrupt party.

One point is new. The matrix M_w hashes the table's hash, so the changed table has another M_w. The adversary can read
M_w at many changed tables and then pick one. The matrix M hashes the table's seed and does not move.

The parties' steps, the caps and the count at the release are those of Flat.Statement.Game. The count reads the gate key,
v and the accept bit in the clear, on the moved seed and the moved Γ. A forgery counts only if each row of the changed
table has a short error. This test also ties the named moves to the table. No party runs it, and the claims say nothing on
a table that fails it. The dealer draws its keys directly, and no claim joins a change with a dealer that uses seeds. -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Change Named Short)

/-- For all dealt keys but a set of chance ε, the evaluator is right after each change that leaves the errors short. -/
def Correct (E : Evaluator) (ε : ℝ) : Prop :=
  keyGenDist.toOuterMeasure {κ | ∃ d : Change, Short (d.moved κ) ∧ ¬ E.Right (d.moved κ)} ≤ .ofReal ε

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (d : Change)
/-- The point at which M_w of the changed table is read. -/
def place (name : Published → Digest) (t : Table) : Fixed := .wMatrix (name (d.table t.toTable).toPublished)
/-- The changed table, with the matrix W that is read there. -/
def changed (t : Table) (W : WMatrix) : Table := ⟨d.table t.toTable, W, t.zMatrix⟩
/-- The state of party i after the change, for the opening key X and the changed table t. -/
def state (X : RQ) (t : Table) (i : Party) (s : State E) : State E := let p := s.secrets
  { s with secrets := { p with table := t, share := d.share C X i p.share
                               handle := d.handle.getD (F.hash (.sharing t.toPublished T N))
                               keys := fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else p.keys j } }
/-- The log and all states after the change. -/
def board (X : RQ) (W : WMatrix) (g : Board F T N) : Board F T N := let t := changed d g.1.pub W
  ({ g.1 with pub := t }, fun i => state F T N C d X t i (g.2 i))
/-- These, with the moved keys. -/
def config (W : WMatrix) (g : Config (scheme F T N)) : Config (scheme F T N) :=
  let b := board F T N C d (ringElement (Keys.ok g.shared)) W (g.log, g.state); ⟨b.1, b.2, d.moved g.shared⟩
/-- The reply to a message that comes before the change. Calls of oracles are answered at all times. -/
def refusal : (x : Move (scheme F T N)) → x.Reply
  | .oracle z => z.dist.support_nonempty.some | .step .. | .corrupt _ => none | .ideal _ x => x.elim
/-- The game's answers. The state says whether the change was made. Only the first change counts. -/
def answer : (x : Move (scheme F T N) ⊕ Change) → Bool × Config (scheme F T N) →
    Prog Oracle Oracle.Ans (Named (Moves F T N) Change x × Bool × Config (scheme F T N))
  | .inl x, s => if s.1 ∨ x.isOracle then (fun r => (r.1, s.1, r.2)) <$> (model F T N).answer x s.2
      else pure (refusal F T N x, s)
  | .inr d, s => if s.1 then pure ((), s) else
      (fun W => ((), true, config F T N C d W s.2)) <$> call (Sum.inl (Sum.inr (place d F.name s.2.log.pub)))
/-- An adversary makes the moves of the game with a dealt key, and it names a change. -/
abbrev Adversary := Given E → Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) (Forgery types)
/-- What the adversary is shown, and the first state. -/
def opening : Prog Oracle Oracle.Ans (Given E × Config (scheme F T N)) :=
  (fun y => let b := begin F T N C y.1 y.2.1; (b.1, ⟨b.2.1, b.2.2, y.2.2⟩)) <$> deal F T N
/-- The chance that A makes a change that leaves all errors short, and then reaches the goal. -/
def chance (win : Goal (scheme F T N) (Forgery types)) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C) (false, y.2)
  (fun won => r.2.1 ∧ Short r.2.2.shared ∧ won) <$> win r.1 r.2.2
/-- The chance of a forgery on a message with no released attempt. -/
abbrev forge := chance F T N C (goal F T N)
end Graupel.Flat.Tamper
