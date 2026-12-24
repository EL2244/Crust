import Gyre.Party.Many.Statement.Game
/-! # The gift in the log of a member: where it stands, and that it stays -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {me : Option Identity} {x : Member} {kind : ℕ} {b : Bytes}
  {y : Bytes × Member}

theorem mem_gifted {e} : e ∈ gifted x ↔ ∃ r, x.phase = .running r ∧ (x.task.kind = .reshare ∧ r.locked ∧ r.plan = .stop) ∧ e = (r.view, 0) := by
  unfold gifted
  cases x.phase <;> simp
theorem mem_logOf {e} : e ∈ logOf x ↔ ∃ a, (a ∈ gifted x ∨ a ∈ x.log) ∧ (x.batch.sid, a) = e := by
  simp only [logOf, List.mem_map, List.mem_append]
/-- A member that has given takes no message that changes its view, its lock or its place in the program. -/
theorem handle_gifted (h : x.handle O H E Ends me kind b = .ok y) : ∀ e ∈ gifted x, e ∈ gifted y.2 := fun e he => by
  obtain ⟨r, ph, ⟨k, lk, pl⟩, rfl⟩ := mem_gifted.1 he
  unfold Member.handle at h
  rw [ph] at h
  split at h
  any_goals contradiction
  rename_i r' e'
  cases e'
  split at h
  · unfold Member.run at h
    simp only [lk, pl] at h
    split at h <;> cases h
  · split_ifs at h
    cases h
    exact mem_gifted.2 ⟨_, rfl, ⟨k, lk, pl⟩, rfl⟩
  · cases h
/-- A gift to an unfit committee stays in the log while the processes keep their places and their entries. -/
theorem State.Broken.mono {p σ Held} {s s' : State p σ Held} {log root} (h : s.Broken log root) (l : ∀ e ∈ s.leaving, e ∈ s'.leaving)
    (k : ∀ n : ℕ, ∀ x ∈ s.procs[n]?, log x.member ≠ [] → ∃ x' ∈ s'.procs[n]?, log x'.member ≠ []) : s'.Broken log root :=
  let ⟨n, a, x, hx, c⟩ := h; ⟨n, l _ a, k n x hx c⟩
end Gyre.Party.Many
