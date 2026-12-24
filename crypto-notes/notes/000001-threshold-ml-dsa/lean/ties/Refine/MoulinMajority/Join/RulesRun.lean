import Refine.MoulinMajority.Join.Base
import Shared.Games.Base.Mean
/-! # How a step runs through binds -/
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : MoulinMajority.Setup} {α β : Type}

theorem next_bind (X : Tables) (p : Prog Query Query.Ans α) (f : α → Prog Query Query.Ans β) (l : Line) :
    next X (p >>= f) l = match next X p l with
      | .done a l' => next X (f a) l' | .wait m k l' => .wait m (fun r => k r >>= f) l' := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact ih _ l
  | ask q k ih =>
    show next X (.ask q fun r => k r >>= f) l = _
    cases q <;> first | rfl | exact ih _ _
theorem exec_bind (X : Tables) (p : Prog Query Query.Ans α) (f : α → Prog Query Query.Ans β) (l : Line) :
    exec X (p >>= f) l = match exec X p l with | (.ok a, l') => exec X (f a) l' | (.stop, l') => (.stop, l') := by
  unfold exec; rw [next_bind]; cases next X p l <;> rfl

theorem exec_map (X : Tables) (p : Prog Query Query.Ans α) (f : α → β) (l : Line) :
    exec X (f <$> p) l = match exec X p l with | (.ok a, l') => (.ok (f a), l') | (.stop, l') => (.stop, l') := by
  rw [map_eq_pure_bind, exec_bind]; rcases exec X p l with ⟨_ | _, _⟩ <;> rfl

theorem next_map (X : Tables) (p : Prog Query Query.Ans α) (f : α → β) (l : Line) :
    next X (f <$> p) l = match next X p l with
      | .done a l' => .done (f a) l' | .wait m k l' => .wait m (fun r => f <$> k r) l' := by
  rw [map_eq_pure_bind, next_bind]
  rcases next X p l with _ | ⟨m, k, l'⟩ <;> rfl

theorem exec_prg_bind (X : Tables) (x : Prg α) (f : α → Prg β) (l : Line) :
    exec X (x >>= f).run l = match exec X x.run l with
      | (.ok (.ok a), l') => exec X (f a).run l' | (.ok (.error e), l') => (.ok (.error e), l')
      | (.stop, l') => (.stop, l') := by
  rw [ExceptT.run_bind, exec_bind]
  rcases exec X x.run l with ⟨(e | a) | _, l'⟩ <;> rfl

theorem next_prg_bind (X : Tables) (x : Prg α) (f : α → Prg β) (l : Line) :
    next X (x >>= f).run l = match next X x.run l with
      | .done (.ok a) l' => next X (f a).run l' | .done (.error e) l' => .done (.error e) l'
      | .wait m k l' => .wait m (fun r => k r >>= ExceptT.bindCont f) l' := by
  rw [ExceptT.run_bind, next_bind]
  rcases next X x.run l with ⟨(e | a), l'⟩ | _ <;> rfl

abbrev Run.prog (x : Run G α) (H : Here G) : Prog Query Query.Ans (Except Halt (α × Here G)) := (x.run H).run

theorem exec_run_bind (X : Tables) (x : Run G α) (f : α → Run G β) (H : Here G) (l : Line) :
    exec X (Run.prog (x >>= f) H) l = match exec X (Run.prog x H) l with
      | (.ok (.ok (a, H')), l') => exec X (Run.prog (f a) H') l' | (.ok (.error e), l') => (.ok (.error e), l')
      | (.stop, l') => (.stop, l') := by
  simp only [Run.prog, StateT.run_bind]
  rw [exec_prg_bind]
  rcases exec X (x.run H).run l with ⟨(e | ⟨a, H'⟩) | _, l'⟩ <;> rfl

theorem next_run_bind (X : Tables) (x : Run G α) (f : α → Run G β) (H : Here G) (l : Line) :
    next X (Run.prog (x >>= f) H) l = match next X (Run.prog x H) l with
      | .done (.ok (a, H')) l' => next X (Run.prog (f a) H') l' | .done (.error e) l' => .done (.error e) l'
      | .wait m k l' => .wait m (fun r => k r >>= ExceptT.bindCont fun y => (f y.1).run y.2) l' := by
  simp only [Run.prog, StateT.run_bind]
  rw [next_prg_bind]
  rcases next X (x.run H).run l with ⟨(e | ⟨a, H'⟩), l'⟩ | _ <;> rfl

theorem run_lift (p : Prg α) (H : Here G) : Run.prog (lift p : Run G α) H = ((·, H) <$> p).run := by
  simp only [Run.prog, lift, StateT.run_lift]; rfl
theorem run_get (H : Here G) : Run.prog (get : Run G (Here G)) H = pure (.ok (H, H)) := rfl
theorem run_set (H H' : Here G) : Run.prog (set H' : Run G PUnit) H = pure (.ok (⟨⟩, H')) := rfl
theorem run_modify (g : Here G → Here G) (H : Here G) : Run.prog (modify g : Run G PUnit) H = pure (.ok (⟨⟩, g H)) := rfl
/-- A failed step halts with the test that the state names. -/
theorem next_failed (X : Tables) (H : Here G) (l : Line) :
    next X (Run.prog (do lift (halt (.failed (← get).why)) : Run G α) H) l = .done (.error (.failed H.why)) l := rfl
end Refine.Moulin
