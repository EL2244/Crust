import Refine.Yedoma.Statement.Release
import Refine.Yedoma.Proof.Script.Model
/-! # The step to Release keeps the present attempt, and it alone closes a run with an answer -/
noncomputable section
namespace Refine.Yedoma.Sign.Model
open Aeneas Aeneas.Std Rust yedoma Classical Script
variable [X : Engine] {α β : Type}

/-- If x tells that the run goes on, its next step is not Release. -/
def Short (x : Grows Bool) : Prop := ∀ s s', x s = some (true, s') → s'.stage ≠ .release
theorem Short.no : Short (pure false) := fun _ _ h => by cases h
theorem Short.bind {x : Grows α} {f : α → Grows Bool} (hf : ∀ a, Short (f a)) : Short (x >>= f) := fun _ _ h => by
  obtain ⟨a, t, -, h2⟩ := run_bind.1 h
  exact hf a _ _ h2
theorem Short.ite {p : Prop} [Decidable p] {x y : Grows Bool} (hx : Short x) (hy : Short y) : Short (if p then x else y) := by
  split <;> assumption
theorem Short.last {x : Grows Unit} {b : Bool} (hx : ∀ s a s', x s = some (a, s') → s'.stage ≠ .release) : Short (x >>= fun _ => pure b) := fun _ _ h => by
  obtain ⟨a, t, h1, h2⟩ := run_bind.1 h
  cases h2; exact hx _ _ _ h1
theorem short_enter (side b) : Short (enter side >>= fun _ => pure b) := .last fun s _ s' h => by
  have : s'.stage = if s.p.flat then Stage.shift side else .fetch side := congrArg Core.stage (enter_core h)
  rw [this]; split <;> nofun
theorem short_after (b) : Short (after 1 >>= fun _ => pure b) := .last fun s _ s' h => by
  show s'.core.stage ≠ _
  rcases after_core h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp [past]
theorem short_mark (side) : Short (modify (fun s : Script => { s with stage := .mark side }) >>= fun _ => pure true) :=
  .last fun _ _ _ h => by cases h; nofun
theorem short_marks (y side) : Short (marks y side) := by
  unfold marks
  repeat' with_reducible first
    | exact short_mark _ | exact Short.no | apply Short.ite | refine Short.bind fun _ => ?_
theorem short_marked (y side) : Short (marked y side) := by
  unfold marked
  repeat' with_reducible first
    | exact short_enter .. | exact short_after _ | exact Short.no | apply Short.ite | refine Short.bind fun _ => ?_

/-- s' has the present attempt and the hashes of s. -/
def Holds (s s' : Script) : Prop := s'.core.minds = s.core.minds ∧ s'.current = s.current
theorem counted_holds {goes : Prop} {n s s'} (h : counted goes n s = some (true, s')) (r : s'.stage = .release) : Holds s s' := by
  by_cases yes : goes
  · obtain ⟨-, c, e | e⟩ := goes_on h yes <;> exact ⟨(congrArg Core.minds e :), (congrArg Core.current e :)⟩
  · refine absurd r ((?_ : Short _) s s' h)
    unfold counted
    rw [if_neg yes]
    refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun more => ?_
    cases more
    · exact .no
    · exact short_after _
theorem keeps_banded (y) : Keeps (banded y) := Keeps.get.bind fun s => by
  split
  · exact (keeps_attempt _).bind fun _ => (Keeps.reply _).bind fun _ => (Keeps.need _).bind fun _ => .pure _
  · exact .pure _
theorem step_holds {y t s s'} (h : step y t s = some (true, s')) (r : s'.stage = .release) : Holds s s' := by
  simp only [step, run_bind, run_get] at h
  obtain ⟨_, _, e, h⟩ := h
  cases e
  cases st : s.stage <;> rw [st] at h
  · refine absurd r ((Short.bind fun whole => ?_ : Short _) s s' h)
    cases whole
    · exact .no
    · exact short_enter 0 true
  · refine absurd r ((Short.bind fun _ => .bind fun _ => .last fun _ _ _ e => ?_ : Short _) s s' h)
    cases e; nofun
  · exact absurd r (short_marks _ _ s s' h)
  · exact absurd r (short_marked _ _ s s' h)
  · obtain ⟨_, _, h1, e⟩ := run_bind.1 h
    cases e
    rcases after_core h1 with ⟨-, e⟩ | ⟨-, e⟩ <;> exact ⟨(congrArg Core.minds e :), (congrArg Core.current e :)⟩
  · obtain ⟨_, s1, h1, h⟩ := run_bind.1 h
    obtain ⟨_, -, -, -, e⟩ := tallies_core h1
    obtain ⟨_, _, e', h⟩ := run_bind.1 h
    cases e'
    have k := counted_holds h r
    rw [e] at k; exact k
  · obtain ⟨_, s1, h1, h⟩ := run_bind.1 h
    have e := keeps_banded _ _ _ _ h1
    have k := counted_holds h r
    exact ⟨k.1.trans (congrArg Core.minds e), k.2.trans (congrArg Core.current e)⟩
  · cases h
theorem next_holds {y t s P s'} (h : next y t s = some (.ok (.send P), s')) (r : s'.stage = .release) : Holds s s' := by
  rcases next_cases h with ⟨-, e⟩ | ⟨b, s1, h1, e, -, hb⟩
  · cases e
  · cases b
    · cases hb.1 rfl
    · have k := step_holds h1 ((congrArg Core.stage e).symm.trans r)
      exact ⟨(congrArg Core.minds e).trans k.1, (congrArg Core.current e).trans k.2⟩
/-- The hash of the present attempt. -/
def present (s : Script) : Option Common.Bytes := s.tries[s.current]?.map (·.cTilde.take 48)
theorem Holds.present {s s' : Script} (h : Holds s s') : present s' = present s := by
  have e (u : Script) : Model.present u = u.core.minds[u.current]?.map (·.ct.take 48) := by
    simp [Model.present, Script.core, Try.mind, Function.comp_def]
  rw [e, e, h.1, h.2]

/-- x keeps the stage. -/
def Stays (x : Grows α) : Prop := ∀ s a s', x s = some (a, s') → s'.stage = s.stage
theorem Keeps.stays {x : Grows α} (h : Keeps x) : Stays x := fun s a s' e => congrArg Core.stage (h s a s' e)
theorem Stays.bind {x : Grows α} {f : α → Grows β} (hx : Stays x) (hf : ∀ a, Stays (f a)) : Stays (x >>= f) := fun s b s' h => by
  obtain ⟨a, t, h1, h2⟩ := run_bind.1 h
  rw [hf a t b s' h2, hx s a t h1]
theorem Stays.forM {l : List α} {f : α → Grows PUnit} (h : ∀ a, Stays (f a)) : Stays (l.forM f) := by
  induction l with
  | nil => exact (Keeps.pure _).stays
  | cons a l ih => exact (h a).bind fun _ => ih
theorem stays_openTop (U x) : Stays (openTop U x) := by
  unfold openTop
  refine Keeps.get.stays.bind fun _ => (Keeps.on _).stays.bind fun _ => (Keeps.on _).stays.bind fun _ => (Keeps.mapM fun _ => ?_).stays.bind fun _ =>
    (Keeps.on _).stays.bind fun _ => (keeps_tagged _).stays.bind fun _ s a s' e => by cases e; rfl
  exact (Keeps.on _).bind fun _ => (keeps_want _ _ _).bind fun _ => Keeps.on _
theorem new_top {p t online approvers mu gates facts limits s P}
    (e : Script.new p t online approvers mu gates facts limits = some (.ok (s, P))) : s.stage = .top := by
  simp only [Script.new, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨c, -, ⟨o, s'⟩, h, e⟩ := e
  have k : Stays (do guarded; facts.forM (openTop approvers); on Build.grow : Grows _) :=
    (Keeps.get.bind fun _ => .ite (.on _) (.pure _)).stays.bind fun _ => (Stays.forM (stays_openTop _)).bind fun _ => (Keeps.on _).stays
  have := k _ _ _ h
  cases o <;> cases e
  exact this

end Refine.Yedoma.Sign.Model
