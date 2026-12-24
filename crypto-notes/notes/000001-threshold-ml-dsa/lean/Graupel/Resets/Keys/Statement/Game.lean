import Graupel.Adaptive.Keys.Statement.Game
import Graupel.Resets.Statement.Game
/-! # Graupel under copies, after keys that the adversary has influenced: the game

The game has three stages, as in Adaptive.Keys.Statement.Game. The adversary first sees ρ, t, the seed of the table and the
shares of the corrupt parties, with no half c0. It then makes a choice, and the game shows the halves c0 of the keys that
the source gives for this choice. It then names one change, and from there on the game is that of Resets.Statement.Game on
the changed values. The dealer keeps its keys, so its choice is empty and the adversary may make it at once. The ideal key
generation draws Γ, the seed values and all errors at the choice, as in IdealKeygen.Game.

No process starts before the change. The change adds values to the halves c0, moves Γ and the seed values, adds a named
vector to each share, and picks the handle and the keys of the pairs of a corrupt and an honest party. The keys that these
pairs had before are never read, and an adversary that wants uniform keys draws them itself. The field whole of the
change is not read here. Key generation names the whole part of a share that does not read the key, and Whole has the
game that reads this form too.

One change serves all processes, so each party has one record. This premise is needed for the code here: the coin key is
a dealt key that no change moves and that reads no share, so a second record under one handle would repeat coins and
pads on a shifted share. A key generation under copies writes several records, and section 5 of proofs/resets-graupel.md gives each record a
coin key of its own.

A forgery counts only if each row of the changed table has a short error (Tamper.Short). The game reads this test with the
secrets of the source, and no party runs it. Changed shares need not define the opening key, so the count at a release
reads a test on the keys of the source, as in Tamper.Release.Game. The budget, the caps and the limits are those of
Resets.Statement.Game. The protocol of key generation, its hints on errors and the differences between the ideal key
generation and KG* of proofs/graupel-keygen.md that IdealKeygen.Game lists are not covered. The claims Seeds and Random, which that list cites,
have no form under copies. -/
noncomputable section
namespace Graupel.Resets.After
export Graupel.Adaptive.After (Source dealer ideal withParts handle Bodies Drawn fill Change Named Short)
open Classical Finset Function Common
open Common (Game)
open Graupel.Tamper.Release (Test)
open Graupel.Release (padInputs)
variable (S : Source) {E : Evaluator} {Z σ : Type} {V : Z → Type}

/-- A move of the game with copies, a change or a choice. -/
abbrev Call := (Move ⊕ Change) ⊕ S.Choice
abbrev Reply : Call S → Type := Drawn (Named Move.Reply Change) S.Choice Bodies
abbrev Adversary (E : Evaluator) := Given E → Prog (Call S) (Reply S) (Bytes × Sig)
variable (F : Primitives E) (T N : ℕ) (C : Finset Party) (ora : (z : Oracle) → Prog Z V z.Ans)
/-- What the adversary sees of a corrupt party: the state with no half c0, no handle and no key. -/
def bare (s : State E) : State E := { s with secrets := { s.secrets with table := fill 0 s.secrets.table, handle := 0, keys := 0 } }
/-- Whether the choice and the change were made, the keys, and the world of the game with copies. -/
structure Play (E : Evaluator) where (chosen changed : Bool) (κ : Keys) (world : World E)
/-- What the adversary is shown, and the first state. -/
def opening : Prog Z V (Given E × Play E) :=
  (fun y => ((fill 0 y.1.table, fun i => if i ∈ C then some (bare (y.2 i)) else none), ⟨false, false, y.1, ⟨y.1.table, y.2, []⟩⟩)) <$>
    (Tamper.dealer F T N).via ora
/-- The world after the change of the keys κ. A pair of a corrupt and an honest party gets the picked key. -/
def changed (d : Change) (κ : Keys) (w : World E) : World E := let t := d.table κ.table
  ⟨t, fun i => let p := (w.dealt i).secrets
    { w.dealt i with secrets := { p with
      table := t, handle := handle F T N d t, share := p.share + d.shares i
      keys := fun j => if i ∈ C ↔ j ∈ C then p.keys j else d.keys (min i j, max i j) } }, []⟩
/-- The answers before the change. Oracle calls alone are served. -/
def early : (x : Move) → Prog Z V x.Reply
  | .oracle z => ora z
  | .start _ | .copy _ | .feed .. => pure .refused
/-- The answers in the three stages, where answer serves the calls of the parties' code. Only the first choice counts, and
only the first change after it. -/
def answering (answer : Secrets → (x : Graupel.Call E) → σ → Prog Z V (x.Ans × σ)) :
    (x : Call S) → Play E × σ → Prog Z V (Reply S x × Play E × σ)
  | .inl (.inl x), (s, u) => if s.changed then
      (fun r => (r.1, { s with world := r.2.1 }, r.2.2)) <$> hosting C ora answer x (s.world, u)
    else (·, s, u) <$> early ora x
  | .inl (.inr d), (s, u) => pure ((), (if s.chosen ∧ ¬ s.changed then
      { s with changed := true, κ := d.moved s.κ, world := changed F T N C d s.κ s.world } else s), u)
  | .inr c, (s, u) => if s.chosen then pure (none, s, u) else
      (fun y => (some y.1, { s with chosen := true, κ := withParts s.κ y }, u)) <$> sample (S.draw c s.κ)

/-! ## Signed messages -/
/-- Process.Released, with a test on the keys κ in place of the reading with the dealt shares. -/
def Passed (test : Test E) (κ : Keys) (p : Process E) (q : Request) (y : Shared) (r : ℕ) : Prop := p.Answered q y r ∧
  ∃ e ∈ p.past, e.run = r ∧ e.input = .values y.values ∧ ∃ t rid view live a k l,
    e.before = .told t rid view live ∧ live a = some k ∧ y.values a = some l ∧ test κ p.state.secrets a k l ∧
    y.pads = padInputs F p.state.secrets (F.hash (.values view y.values)) a k l
/-- A rule says which messages count as signed, from the keys and the world. -/
abbrev Rule (E : Evaluator) := Keys → World E → Bytes → Prop
/-- The counts at the opening and at the last message, which read no key. -/
def opened : Rule E := fun _ w => w.Signed F C .opened
def answered : Rule E := fun _ w => w.Signed F C .answered
/-- The count at a release, which the test decides. -/
def passed (test : Test E) : Rule E := fun κ w msg => ∃ (q : Request) (y : Shared), q.msg = msg ∧ (q.signers \ C).Nonempty ∧
  ∀ j ∈ q.signers \ C, ∃ p ∈ w.procs, p.start.party = j ∧ ∃ r, Passed F test κ p q y r
/-- The verdict: a change that left all errors short, and a valid signature on a message that does not count as signed,
within the budget and the caps. -/
def verdict (signed : Rule E) (f : Bytes × Sig) (s : Play E) : Prog Z V Bool :=
  (fun ok => decide (s.changed ∧ Short s.κ ∧ ok ∧ ¬ signed s.κ s.world f.1 ∧ s.world.Within C)) <$>
    accepts (fun x => ora (.H x)) 55 s.world.table.pk f.1 f.2
/-- The game in the random oracle model. -/
def game (signed : Rule E) : Game (Given E) (Reply S) (Bytes × Sig) :=
  .on Oracle.dist ((fun y => (y.1, y.2, ())) <$> opening F T N C call)
    (answering S F T N C call fun p x u => (·, u) <$> primitives F p.keys x) fun f g => verdict C call signed f g.1
/-- The chance that A forges under the rule. -/
def forge (signed : Rule E) (A : Adversary S E) : ℝ := (game S F T N C signed).chance A
end Graupel.Resets.After
