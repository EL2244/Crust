import Refine.GlazeLasting.Proof.Session.Gate
/-! # An ended session refuses each step -/
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (Runs)
open MoulinUnaided.Wire (coinOf)

theorem turn_ended {s : session.Session} (h : s.stage.val = 255) (k : U8) (hk : k.val < 255) : s.turn k = ok (.Err .State, s) := by
  have e : session.ENDED = s.stage := UScalar.eq_of_val_eq (by simp [h, session.ENDED, U8.rMax])
  have n : decide (s.stage = k) = false := decide_eq_false fun c => by rw [c] at h; omega
  simp [session.Session.turn, check_eq, n, e]
theorem ended_law [glaze_lasting.Ext] [Matrix.Drawn] (s : session.Session) (L dg Y i t) (h : s.stage.val = 255) (f : (planOf s.plan).Fits) :
    s.uploaded L dg Y i = .ok (.Err .State, s) ∧ Runs (s.project t) (Matrix.read (coinOf t) (planOf s.plan).n) (fun r _ => r = (.Err .State, s)) ∧
    s.projected Y i = .ok (.Err .State, s) ∧ session.Session.impl.early s L t dg = .ok (.Err .State, s) ∧ s.test_early L dg Y i = .ok (.Err .State, s, L) ∧
    s.multiply L = .ok (.Err .State, s) ∧ s.multiplied Y i = .ok (.Err .State, s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [session.Session.uploaded, turn_ended h, branch_err, residual_err]
  · have := Runs.map (g := id) (f := fun m => s.project_on m) (R := fun r _ => r = (.Err .State, s)) (Matrix.Drawn.read t s.plan.opened.len (by simpa using (sizes f).2.2))
      fun m _ _ _ => by simp [session.Session.project_on, turn_ended h, branch_err, residual_err]
    simpa [session.Session.project, planOf, Plan.n] using this
  · simp [session.Session.projected, turn_ended h, branch_err, residual_err]
  · simp [session.Session.impl.early, turn_ended h, branch_err, residual_err]
  · simp [session.Session.test_early, turn_ended h, branch_err, residual_err]
  · simp [session.Session.multiply, turn_ended h, branch_err, residual_err]
  · simp [session.Session.multiplied, turn_ended h, branch_err, residual_err]

end Refine.GlazeLasting.Session
