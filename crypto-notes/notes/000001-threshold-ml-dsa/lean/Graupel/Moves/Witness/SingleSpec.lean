import Graupel.Moves.Witness.Spec
/-! # Graupel under adaptive corruption across resharing: the game with one committee lies inside this game

Each adversary of the game with one committee in three stages has a written counterpart here, which talks to committee 0
alone. It wins at least as often, after the dealer and after the ideal key generation. The claim covers adversaries that
pick no handle, since a picked handle is the name of the sharing there and enters the hash of the name here. -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Control (raised outOf)
open Graupel.Tamper.Release (Test Answered Opens Clear)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (S : Source)

/-- The scheme, the calls and the adversaries of the game with one committee, at the threshold and size of committee 0. -/
abbrev One := Adaptive.scheme F.base (L.t 0) (L.n 0)
abbrev OneCall := Adaptive.After.Call S F.base (L.t 0) (L.n 0)
abbrev OneAdversary := Adaptive.After.Adversary S F.base (L.t 0) (L.n 0)
/-- An oracle call of that game. The PRF is called on an input of signing. -/
def lift : (z : Adaptive.Query) → Prog (Query kem.CT) Query.Ans z.Ans
  | .inl z => call (R := Query.Ans) (.inl (.inl z))
  | .inr z => call (R := Query.Ans) (.inr (z.1, .base z.2))
/-- The machine as a party of that game: its state of signing, with the keys of its store. -/
def party (m : Machine E L kem) : State E :=
  m.1.held.elim ⟨⟨0, 0, 0, m.1.table, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩ fun s => { s with secrets.keys := m.2.held }
/-- Whether the choice and the change were made, and the log of that game. -/
structure Seen where (chosen changed : Bool) (log : Log (One F))
/-- The counterpart makes the tests of that game on this log. It refuses an input that no party reads, and it passes all other
calls on to committee 0. -/
def relaying : (x : OneCall F S) → Seen F → Prog (Call F S) (Replies F S) (Adaptive.After.Reply S F.base (L.t 0) (L.n 0) x × Seen F)
  | .inl (.inl (.oracle z)), w => (·, w) <$> moves F S (asks F (lift z))
  | .inl (.inl (.step i run x)), w => if w.changed ∧ Falls.Steps F.base _ _ w.log i run x then
      (fun o => (some (o, Graupel.notes o), { w with log := w.log.add (.step i run x o (Graupel.notes o)) })) <$>
        if (input ⟨i, L.t 0, L.n 0, w.log.pub, 0, 0, 0⟩ x).isSome then
          (fun y => (outOf y).getD .refused) <$> moves F S (say F (0, i) run (raised 0 x)) else pure .refused
    else pure (none, w)
  | .inl (.inl (.corrupt i)), w => if (Adaptive.model F.base _ _).corruptible w.log i ∧ ¬ w.log.Corrupt i then
      (fun y => (y.map fun h => (party h.1, h.2.map party), { w with log := w.log.add (.corrupt i) })) <$> moves F S (fall F (0, i))
    else pure (none, w)
  | .inl (.inl (.ideal _ x)), _ => x.elim
  | .inl (.inr d), w => (·, { w with changed := w.changed || w.chosen }) <$> call (R := Replies F S) (.inl (.inr d))
  | .inr c, w => (·, { w with chosen := true }) <$> call (R := Replies F S) (.inr c)
/-- The counterpart of A. -/
def single (A : OneAdversary F S) : Adversary F S := fun y =>
  (fun r => (r.1.msg, r.1.sig)) <$> (A (y.1, fun _ => none)).serve (relaying F S) ⟨false, false, y.1, []⟩
/-- Marks a change that picks a handle. -/
def picks : OneCall F S → Bool | .inl (.inr d) => d.handle.isSome | _ => false
/-- At each of the five counts the counterpart wins at least as often as A. It makes no more calls, and no request to reshare. -/
def Covers : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S (A : OneAdversary F S),
  (∀ qH M, Adaptive.After.Bounded F.base _ _ A qH M → Bounded F (single F S A) qH M 0) ∧
  ((∀ y, Law.Calls (picks F S) (A y) 0) →
    (∀ moment, Adaptive.After.forge S F.base _ _ moment A ≤ forge F S moment (single F S A)) ∧
    ∀ test ∈ ({Answered, Opens, Clear} : Set (Test E)), Adaptive.After.forgeBy S F.base _ _ test A ≤ forgeBy F S test (single F S A))
/-- So each adversary of the adaptive game with a dealt key keeps its chance here, up to that of long errors of the dealer. -/
def Dealt : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adaptive.Adversary F.base (L.t 0) (L.n 0)),
  let B := single F dealer (Adaptive.After.Control.plain F.base _ _ A)
  (∀ moment, Adaptive.forge F.base _ _ moment A ≤ forge F dealer moment B + 2 ^ (-993 : ℝ)) ∧
  Adaptive.forgeClear F.base _ _ A ≤ forgeBy F dealer Clear B + 2 ^ (-993 : ℝ) ∧
  (1 ≤ L.t 0 → Adaptive.forgeUnreleased F.base _ _ A ≤ forgeBy F dealer Opens B + 2 ^ (-993 : ℝ))
end Graupel.Reshare.Moves.Control
