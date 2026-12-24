import Refine.GlazeLevers.Proof.Session.Upload
import Refine.GlazeLevers.Proof.Session.Project
import Refine.GlazeLevers.Proof.Session.Projected
import Refine.GlazeLevers.Proof.Session.Test
/-! # The steps of a session meet their text -/
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Rust glaze_lasting_levers
open Glaze (Runs)
open MoulinUnaided.Wire (branch_err residual_err)

theorem turn_ended {s : session.Session} (h : s.stage.val = 255) (n : U8) (hn : n.val ≠ 255) : session.Session.turn s n = .ok (.Err .State, s) := by
  have e : s.stage = session.ENDED := UScalar.eq_of_val_eq (by simp [h, session.ENDED, U8.rMax])
  have : s.stage ≠ n := fun z => hn (z ▸ h)
  simp [session.Session.turn, this, GlazeLasting.check_eq, ← e]
theorem ended_law [Ext] [Matrix.Laws] (s : session.Session) (L dg Y i u q b t) (h : s.stage.val = 255) (f : (planOf s.plan).Fits) :
    s.uploaded L dg Y i u q b = .ok (.Err .State, s) ∧
    Runs (s.project t) (Matrix.read (Matrix.sizes s.plan.class) (bytes t.val) (planOf s.plan).n) (fun r _ => r = (.Err .State, s)) ∧
    s.projected Y i = .ok (.Err .State, s) ∧ session.Session.impl.early s L t dg = .ok (.Err .State, s) ∧ s.test_early L dg Y i = .ok (.Err .State, s, L) ∧
    s.multiply L = .ok (.Err .State, s) ∧ s.multiplied b = .ok (.Err .State, s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [session.Session.uploaded, turn_ended h, branch_err, residual_err]
  · have fs := Sums.fits_small f; have := Sums.degree_val; have := usize_big
    obtain ⟨n, e, hn⟩ := WP.spec_imp_exists (Usize.mul_spec (x := glaze_lasting_samples.params.DEGREE) (y := s.plan.samples) (by simp only [planOf] at fs; rw [Sums.degree_val]; omega))
    have en : n.val = (planOf s.plan).n := by rw [hn, Sums.degree_val]; rfl
    have := Runs.map (g := id) (f := fun m => s.project_on m) (R := fun r _ => r = (.Err .State, s)) (Matrix.Laws.read s.plan.class t n (by omega))
      fun m _ _ _ => by simp [session.Session.project_on, turn_ended h, branch_err, residual_err]
    simpa [session.Session.project, e, en] using this
  · simp [session.Session.projected, turn_ended h, branch_err, residual_err]
  · simp [session.Session.impl.early, turn_ended h, branch_err, residual_err]
  · simp [session.Session.test_early, turn_ended h, branch_err, residual_err]
  · simp [session.Session.multiply, turn_ended h, branch_err, residual_err]
  · simp [session.Session.multiplied, turn_ended h, branch_err, residual_err]
theorem claim : Claim := fun w _ _ _ _ _ _ _ _ _ _ _ _ _ _ b => {
  upload := fun p sid dg _ _ hl hp hk h1 h2 => upload_law w p sid dg hl hp hk h1 h2
  uploaded := fun dg _ _ i u q x h hl on hy lx => uploaded_law w dg i u q x h hl on hy lx
  project := fun t h => project_law w t h
  projected := fun i h hy => projected_law w i h hy
  early := fun t dg h hl on => early_law t dg h hl on
  testEarly := fun dg _ _ i h hl on hy => testEarly_law w dg i h hl on hy
  multiply := fun h hl => multiply_law w b h hl
  multiplied := fun x h => multiplied_law w x h
  ended := ended_law }

end Refine.GlazeLevers.Session
