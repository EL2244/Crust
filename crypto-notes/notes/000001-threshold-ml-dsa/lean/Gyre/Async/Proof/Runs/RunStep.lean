import Mathlib
import Gyre.Async.Statement.Model.Step

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}

theorem step_start {p : P} (hp : c.cor p = false) (life : ℕ) :
    c.step Faults.none (.start p life) σ =
      some { σ with procs := σ.procs ++ [⟨p, σ.procs.length, true, fun _ => [], []⟩] } := by
  simp [Ctx.step, hp, Faults.none]

theorem step_approve {pid : ℕ} {x : Proc P A} {y : Task P A} (hx : σ.running pid = some x)
    (hy : c.mayApprove y = true) :
    c.step Faults.none (.approve pid y) σ = some (σ.add pid x { facts := [.ok y] }) := by
  simp [Ctx.step, hx, hy, Faults.none]

theorem step_read {pid w : ℕ} {x : Proc P A} {e : Entry P A} (hx : σ.running pid = some x)
    (he : c.valid Faults.none (c.auth σ) w (x.logs w) e = true) :
    c.step Faults.none (.read pid w e) σ =
      some { σ with procs := σ.procs.set pid { x with logs := fun w' => if w' = w then x.logs w ++ [e] else x.logs w' } } := by
  simp [Ctx.step, hx, he, Faults.none]

theorem step_loc {pid : ℕ} {x : Proc P A} {a : Local P A} {r : Res P A} (hx : σ.running pid = some x)
    (hr : c.act Faults.none (c.auth σ) x a = some r) :
    c.step Faults.none (.loc pid a) σ = some (σ.add pid x r) := by
  simp [Ctx.step, hx, hr]

theorem step_arrive {pid idx : ℕ} {x : Proc P A} {y : Ev P (P × Msg P A)} (hx : σ.running pid = some x)
    (hy : σ.net[idx]? = some y) (hp : y.x.1 = x.party) :
    c.step Faults.none (.arrive pid idx) σ =
      some (σ.add pid x { facts := c.take Faults.none (c.auth σ) x y.p y.x.2 }) := by
  simp [Ctx.step, hx, hy, hp]

theorem running_add_self {pid : ℕ} {x : Proc P A} {r : Res P A} (hx : σ.running pid = some x) :
    (σ.add pid x r).running pid = some { x with mem := r.facts ++ x.mem } := by
  have hl : pid < σ.procs.length := by
    simp only [State.running, Option.filter_eq_some_iff] at hx
    exact (List.getElem?_eq_some_iff.1 hx.1).1
  have hup : x.up = true := by
    simp only [State.running, Option.filter_eq_some_iff] at hx
    exact hx.2
  simp [State.running, State.add, List.getElem?_set_self hl, hup]

theorem running_add_other {pid pid' : ℕ} {x : Proc P A} {r : Res P A} (h : pid' ≠ pid) :
    (σ.add pid x r).running pid' = σ.running pid' := by
  simp [State.running, State.add, List.getElem?_set_ne (Ne.symm h)]

theorem net_add {pid : ℕ} {x : Proc P A} {r : Res P A} :
    (σ.add pid x r).net = σ.net ++ r.posts.map fun y => ⟨pid, x.party, y⟩ := rfl

theorem sigs_add {pid : ℕ} {x : Proc P A} {r : Res P A} :
    (σ.add pid x r).sigs = (r.sigs.map fun y => ⟨pid, x.party, y⟩) ++ σ.sigs := rfl

end JoinRun
end Gyre.Async
