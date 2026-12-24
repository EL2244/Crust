import ShortLived.Statement.Veiled
import Common.Hops.Main
/-! # The boxes of commitments differ

With one possible opening a caller tells the early box from the late one, so the terms of `Veiling` for hidden openings cannot
be 0. With one possible digest the late box is lost at a noted digest. And a deferred secret can raise a caller's chance, so
`Deferring` is no equality. -/
noncomputable section
namespace ShortLived.Witness
open Common Common.Hop Veiled Classical Function
set_option linter.unusedSimpArgs false

/-- Commits, calls the oracle at the one opening, and says whether the digests agree. -/
def guessOpening : Caller (Call.Reply (H := Unit) (Sd := Unit) (D := Bool) (W := Unit) (Pd := fun _ : Unit => Unit)) := fun _ =>
  .ask (.commit () () (PMF.pure ()) fun _ => ()) fun v => .ask (.ask () ()) fun y => .ret (v.map (·.1) == some y.1)
/-- Notes the one digest, and then commits. -/
def noteFirst : Caller (Call.Reply (H := Unit) (Sd := Unit) (D := Unit) (W := Unit) (Pd := fun _ : Unit => Unit)) := fun _ =>
  .ask (.note () ()) fun _ => .ask (.commit () () (PMF.pure ()) fun _ => ()) fun _ => .ret true
/-- Commits, and looks at the one opening. -/
def lookAfter : Caller (Call.Reply (H := Unit) (Sd := Unit) (D := Unit) (W := Unit) (Pd := fun _ : Unit => Fin 2)) := fun _ =>
  .ask (.commit () () (PMF.pure ()) fun _ => 0) fun _ => .ask (.look () ()) fun _ => .ret true
def BoxesDiffer : Prop :=
  ((early Unit Unit Bool Unit _).chance guessOpening = 1 ∧ (late Unit Bool Unit _ ∅).chance guessOpening = 1 / 2) ∧
  ((early Unit Unit Unit Unit _).chance noteFirst = 1 ∧ (late Unit Unit Unit _ ∅).chance noteFirst = 0) ∧
  (late Unit Unit Unit _ ∅).chance lookAfter = 1 / 2 ∧ (late Unit Unit Unit _ Set.univ).chance lookAfter = 1

theorem boxesDiffer : BoxesDiffer := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals first | rw [early, Moment.chance_box] | rw [late, Moment.chance_box]
  all_goals
    simp [Moment.rest, guessOpening, noteFirst, lookAfter, earlyHost, lateHost, Late.read, Veiled.Cell.law, SmallRange.factored,
      Prog.serve, bind, Prog.bind, pure, call, sample, Functor.map, lazy, unif, PMF.bind_apply, tsum_fintype, update,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
end ShortLived.Witness
