import Graupel.Adaptive.Whole.Statement.Front
import Graupel.Statement.IdealKeygen.Game
/-! # Graupel under adaptive corruption, after keys that the adversary has influenced: the game

The game has three stages. The adversary first sees ρ, t and the seed of the table, with no half c0. It then makes a
choice, and the game shows the halves c0 of the keys that the source gives for this choice. It then names one change, and
from there on the game is that of Adaptive.Game on the changed values. There are two sources. The dealer keeps its keys,
so its choice is empty and the adversary may make it at once. The ideal key generation draws Γ, the seed values and all
errors at the choice, as in IdealKeygen.Game.

Parties may be corrupted at each stage, fewer than T in all. No party runs a step before the change, and a corruption
before it shows the share alone. The change is that of Tamper.Game. It adds values to the halves c0, moves Γ and the seed
values, adds a named vector to each share, and picks the handle and the keys of the pairs that hold a party corrupted by
then. The keys that these pairs had before are never read, and an adversary that wants uniform keys draws them itself.
All other keys stay uniform and are shown when a holder is corrupted. The field whole of the change is not read: under that form one later corruption
would show the opening key.

A forgery counts only if each row of the changed table has a short error (Tamper.Short). The game reads this test with
the secrets of the source, and no party runs it. Changed shares need not define the opening key, so the record of
releases reads a test on the keys of the source, as in Tamper.Release.Game.

Not covered: the protocol of key generation and its hints on errors, further runs of it, and the differences between the
ideal key generation and KG* of proofs/graupel-keygen.md that IdealKeygen.Game lists. The last point of that list reads otherwise here, since the
PRF is a random oracle under real keys. The limits of Adaptive.Game hold here too. -/
noncomputable section
namespace Graupel.Adaptive.After
export Graupel.Falls (Given Moves)
export Graupel.IdealKeygen (Bodies Drawn fill)
export Graupel.Tamper (Change Named Near Short)
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper.Release (Test)
open Graupel.Release (Entry padInputs)

/-- What the adversary chooses, and the law of the halves c0, of Γ and of the seed values for a choice. -/
structure Source where (Choice : Type) (draw : Choice → Keys → PMF (Bodies × Gamma × (Fin 3 → Parts)))
/-- The parts of the keys that a source may draw again. -/
def parts (κ : Keys) : Bodies × Gamma × (Fin 3 → Parts) := ((κ.table.bodiesSk, κ.table.bodiesOk), κ.Γ, κ.sk.2)
/-- The keys with these parts. -/
def withParts (κ : Keys) (y : Bodies × Gamma × (Fin 3 → Parts)) : Keys :=
  { κ with table := fill y.1 κ.table, Γ := y.2.1, sk := (κ.sk.1, y.2.2) }
/-- The dealer keeps its keys. -/
abbrev dealer : Source := ⟨Unit, fun _ κ => .pure (parts κ)⟩
/-- The ideal key generation draws them for the coset of Γ and the sampler of seed values that the adversary names. -/
abbrev ideal : Source := ⟨IdealKeygen.Choice, fun c κ => (c.draw κ).map parts⟩

variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- A move of Adaptive.Game, a change or a choice. -/
abbrev Call := (Move (scheme F T N) ⊕ Change) ⊕ S.Choice
abbrev Reply : Call S F T N → Type := Drawn (Named (Moves F T N) Change) S.Choice Bodies
abbrev Adversary := Given E → Prog (Call S F T N) (Reply S F T N) (Forgery types)
/-- What a corruption shows before the change: the state with no half c0, no handle and no key. -/
def bare (s : State E × List (State E)) : State E × List (State E) :=
  ({ s.1 with secrets := { s.1.secrets with table := fill 0 s.1.secrets.table, handle := 0, keys := 0 } }, s.2)
/-- The answers before the change. Steps are refused. -/
def early : (x : Move (scheme F T N)) → Config (scheme F T N) → Prog Query Query.Ans (x.Reply × Config (scheme F T N))
  | .step .., g => pure (none, g)
  | .corrupt i, g => (fun r => (r.1.map bare, r.2)) <$> (model F T N).answer (.corrupt i) g
  | x, g => (model F T N).answer x g
/-- The handle after the change: the picked one, or else the hash of the changed table t. -/
def handle (d : Change) (t : Table) : Digest := d.handle.getD (F.hash (.sharing t.toPublished T N))
/-- The log and all states after the change of the keys κ. A pair of a corrupted and an honest party gets the picked key. A
corrupted party takes no step, so the key of two such parties is never read. -/
def changed (d : Change) (κ : Keys) (g : Config (scheme F T N)) : Config (scheme F T N) := let t := d.table κ.table
  ⟨{ g.log with pub := t }, fun i => let s : State E × List (State E) := g.state i; let p := s.1.secrets
    ({ s.1 with secrets := { p with
      table := t, handle := handle F T N d t, share := p.share + d.shares i
      keys := fun j => if g.log.Corrupt i ↔ g.log.Corrupt j then p.keys j else d.keys (min i j, max i j) } }, s.2), ()⟩
/-- The entries that a move adds to the record: one for each attempt that a step W3 answers and that meets the test. -/
def entries (test : Test E) (κ : Keys) (g : Config (scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.responseShares _, _) =>
    let s : State E := (g.state i).1
    match s.run run with
    | .told _ _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if test κ s.secrets a k l then some (i, run, padInputs F s.secrets (F.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- Whether the choice and the change were made, the keys, the state of Adaptive.Game and the record. -/
structure Play where (chosen changed : Bool) (κ : Keys) (g : Config (scheme F T N)) (record : List Entry)
/-- The game's answers. Only the first choice counts, and only the first change after it. -/
def answer (test : Test E) : (x : Call S F T N) → Play F T N → Prog Query Query.Ans (Reply S F T N x × Play F T N)
  | .inl (.inl x), s => if s.changed then
      (fun r => (r.1, { s with g := r.2, record := entries F T N test s.κ s.g x r.1 ++ s.record })) <$> (model F T N).answer x s.g
    else (fun r => (r.1, { s with g := r.2 })) <$> early F T N x s.g
  | .inl (.inr d), s => pure ((), if s.chosen ∧ ¬ s.changed then
      { s with changed := true, κ := d.moved s.κ, g := changed F T N d s.κ s.g } else s)
  | .inr c, s => if s.chosen then pure (none, s) else
      (fun y => (some y.1, { s with chosen := true, κ := withParts s.κ y })) <$> sample (S.draw c s.κ)
/-- What the adversary is shown, the dealer's keys, and the first state of Adaptive.Game. -/
def opening : Prog Query Query.Ans (Given E × Keys × Config (scheme F T N)) :=
  (fun y => ((fill 0 y.1.table, fun _ => none), y.1, ⟨⟨y.1.table, []⟩, fun i => (y.2 i, []), ()⟩)) <$>
    (Tamper.dealer F T N).via fun z => call (R := Query.Ans) (.inl z)
/-- The chance that A makes a choice and a change that leaves all errors short, and then forges on a message that meets
new, which reads the record and the log. -/
def chance (test : Test E) (new : List Entry → Log (scheme F T N) → Forgery types → Prop) (A : Adversary S F T N) : ℝ :=
  (Env.random Query.law).Pr do
    let y ← opening F T N
    let r ← (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩
    (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$> (model F T N).forged 4 (new r.2.record) r.1 r.2.g
/-- The count at the opening or at the last message, which reads no record. -/
def forge (moment : Moment) := chance S F T N (fun _ _ _ _ _ => True) fun _ => Unsigned F T N moment
/-- The count at a release, which the test decides. -/
def forgeBy (test : Test E) := chance S F T N test fun l w f => ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f
end Graupel.Adaptive.After
