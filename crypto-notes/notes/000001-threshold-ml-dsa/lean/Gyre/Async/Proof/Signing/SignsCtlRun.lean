import Gyre.Async.Proof.Runs.RunOutGive
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Gyre.Async.Base.Ctl
open Gyre.Async.JoinRun
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] (o : Out ℕ A)
def new (q : ℕ) (m : List (Fact ℕ A)) : Proc ℕ A := ⟨q, q, true, fun _ => [], m⟩
variable (c : Ctx K A ℕ) (keys : List (List A)) (sh : Share A)
variable {o c keys sh}

structure Engine (c : Ctx K A ℕ) (c' : Proc ℕ A → Ctx K A ℕ) (F : Faults)
    (step : Act ℕ A → State ℕ A → Option (State ℕ A)) : Prop where
  other : ∀ a σ, (∀ pid b, a ≠ .loc pid b) → step a σ = c.step .none a σ
  loc : ∀ pid b σ, step (.loc pid b) σ = (σ.running pid).bind fun x =>
    ((c' x).act (if b matches .join _ then F else .none) (c.auth σ) x b).map (σ.add pid x)
  cor : c.cor = fun q => decide (q = 3)
  nodes : c.I.N = 256
  flags : F = .none ∨ F = .only .joinAnyShare
namespace Engine
variable {c' : Proc ℕ A → Ctx K A ℕ} {F step} (e : Engine c c' F step)
include e
theorem committee : c.committeeOk r4 = true := by simp [Ctx.committeeOk, r4, Committee.n, e.cor, e.nodes]
end Engine
end Gyre.Async.Base.Ctl
