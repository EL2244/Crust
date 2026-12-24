import Processor.Call
/-! What a call refuses, and what calls out leave open. -/
namespace Threshold.Processor.Control
open Isa Isa.Core
variable {c : Call} {s t : State} {k : Nat} {l : List (Ev Lang.Store)}

theorem read_inside {a n b} (h : c.read s a n = some b) : inside (c.rights.read ++ c.rights.write) a n := by
  unfold Call.read at h; split at h <;> simp_all
theorem leave_stack {keep free} (x : c.T.link = none) (h : c.leave s keep free = some t) : inside [c.rights.stack] (val s c.T.sp) 8 := by
  simp only [Call.leave, x] at h; split at h <;> simp_all
theorem leave_junk {keep free r} (x : c.T.link = some r) (h : c.leave s keep free = some t) (a : W)
    (ha : c.rights.stack.1 ≤ a.toNat ∧ a.toNat < val s c.T.sp) : t.mem a = (c.junk s).mem a := by
  simp only [Call.leave, x] at h; cases h; simp [ha]
theorem out_guard (h : c.out k s = some (l, t)) : val s (c.T.args.getD 0 0) = c.P.caller.getD 0 0 ∧ (val s c.T.sp + c.over) % 16 = 0 := by
  unfold Call.out at h
  by_cases g : val s (c.T.args.getD 0 0) = c.P.caller.getD 0 0 ∧ (val s c.T.sp + c.over) % 16 = 0
  · exact g
  · simp only [guard, bind, Option.bind] at h; split at h <;> simp_all [failure]
theorem commit_upper (h : c.out 1 s = some (l, t)) : ∃ u, c.leave s c.T.held c.foreign = some u ∧ t.reg c.T.res = u.reg c.T.res >>> 32 <<< 32 + 1 := by
  simp only [Call.out, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, a, -, u, e, h⟩ := h
  simp only [show ¬ (1 = 2) by decide, show ¬ (1 = 3) by decide, ite_false, Option.bind_eq_some_iff] at h
  obtain ⟨b, -, h⟩ := h
  cases h; exact ⟨u, e, by simp⟩
theorem hash_guard {O d} (h : c.hash O d k s = some (l, t)) : let x (j : Nat) := load s.mem (val s c.T.fp + 8 + 8 * j) 8
    inside c.rights.write (x (2 * k)) (x (2 * k + 1)) ∧ (∃ w, l.head? = some (.leak w) ∧ w[4]? = some (load s.mem (val s c.T.fp) 8)) ∧
    ∃ u, c.leave s (c.T.sp :: c.T.fp :: c.T.kept) (fun a => val s c.T.fp ≤ a ∧ a < c.P.work + c.work) = some u ∧ t.reg = u.reg := by
  simp only [Call.hash, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, -, ⟨⟩, g, u, e, h⟩ := h
  cases h
  exact ⟨(by simpa [guard] using g : _ ∧ _).2, ⟨_, rfl, rfl⟩, u, e, rfl⟩
theorem last_sp (h : val s c.T.sp ≠ c.top + c.over) : c.last s = [.fault] := by simp [Call.last, h]
theorem endless {move} (h : ¬ ∃ l, c.Ends move s l) : c.result move s = [.fault] := by simp only [Call.result, dite_eq_right h]
theorem settle_refuses : settle ([1], []) [.commit ([1, 2], []), .leak [1, 2]] = [.fault] ∧
    settle ([1], []) [.commit ([2], []), .leak [1]] = [.commit ([2], []), .fault] := ⟨rfl, rfl⟩
theorem allow_stack {R : Rights} {a b : Nat} {e : Event} (h : R.allow a b e) (w : ¬ inside (R.read ++ R.write) e.addr.toNat e.size) (r : e.isStore = false)
    (n : e.size ≠ 0) : e.addr.toNat = a ∧ e.size ≤ 8 ∧ inside [R.stack] a (b - a) := by
  unfold Machine.Rights.allow at h; split at h <;> simp_all
theorem allow_push {R : Rights} {a b : Nat} {e : Event} (h : R.allow a b e) (l : b < a) : e.isStore ∧ 8 ≤ e.size ∧ a - b ≤ 16 ∧ inside [R.stack] b (a - b) := by
  unfold Machine.Rights.allow at h; simp_all
end Threshold.Processor.Control
