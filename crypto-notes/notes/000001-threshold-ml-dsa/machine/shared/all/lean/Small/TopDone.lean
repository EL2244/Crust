import Small.Call
/-! Only a commit counts. -/
namespace Small
open Threshold Threshold.Processor

variable {c : Call} {s s' : State}
theorem both {α β : Type} {a x : α} {b y : β} (e : some (a, b) = some (x, y)) : a = x ∧ b = y := Prod.mk.inj (Option.some.inj e)
theorem pushed_done {R sp k v n w} (e : pushed R s sp k v n = some (s', w)) : s'.done = s.done := by
  unfold pushed at e
  simp only [Option.ite_none_right_eq_some] at e
  rw [← (both e.2).1]; rfl
theorem popped_done {R sp k v w} (e : popped R s sp k = some (v, s', w)) : s'.done = s.done := by
  unfold popped at e
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
  rw [← e.2.2.1]; rfl
theorem run_done {R : Rights} {f} {o : Mop} {w} (e : o.run R s f = some (s', w)) : s'.done = s.done := by
  cases o
  case vec op w d a b => cases b <;> simp only [Mop.run, reduceCtorEq] at e <;> rw [← (both e).1] <;> rfl
  case jump k off =>
    cases k <;> simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    · rw [← (both e).1]
    · obtain ⟨_, -, e⟩ := e; rw [← (both e).1]; split <;> rfl
  case call sp t =>
    cases sp <;> simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e <;> obtain ⟨_, -, ⟨_, _⟩, e', e⟩ := e <;>
      rw [← (both e).1]
    · rw [← (both e').1]; rfl
    · exact (pushed_done e' :)
  case ret sp =>
    cases sp <;> simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    · rw [← (both e).1]
    · obtain ⟨⟨_, _, _⟩, e', e⟩ := e; rw [← (both e).1]; exact (popped_done e' :)
  case pop =>
    simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨_, _, _⟩, e', e⟩ := e; rw [← (both e).1]; exact (popped_done e' :)
  case push => exact pushed_done e
  case put => simp only [Mop.run, Option.ite_none_right_eq_some] at e; rw [← (both e.2).1]
  case div2 => simp only [Mop.run, Option.ite_none_right_eq_some] at e; rw [← (both e.2).1]; rfl
  case alu =>
    simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some] at e
    obtain ⟨_, -, -, e⟩ := e; rw [← (both e).1]; rfl
  case pick =>
    simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, -, _, -, _, -, e⟩ := e; rw [← (both e).1]; rfl
  case get => simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨_, -, e⟩ := e; rw [← (both e).1]; rfl
  case cmp => simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨_, -, e⟩ := e; rw [← (both e).1]
  case setb => simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨_, -, e⟩ := e; rw [← (both e).1]; rfl
  all_goals simp only [Mop.run] at e; rw [← (both e).1]; rfl
theorem leave_done {regs free} (e : c.leave s regs free = some s') : s'.done = s.done := by
  simp only [Call.leave, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨_, _⟩, e', e⟩ := e
  rw [← Option.some.inj e]; exact (run_done e' :)

end Small
