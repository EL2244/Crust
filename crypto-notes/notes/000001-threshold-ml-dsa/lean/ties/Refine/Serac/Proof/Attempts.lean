import Refine.Serac.Proof.Attempts.Join
import Refine.Serac.Proof.Attempts.Step
import Refine.Serac.Proof.Attempts.Leaves
/-! # A batch of attempts -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
variable [X : serac.Ext]

theorem attemptsLaysOut_holds : Attempts.LaysOut := Att.laysOut
theorem attemptsStarts_holds : Attempts.Starts := Att.starts
theorem attemptsSteps_holds : Attempts.Steps := fun W _ b _ reply F P => ⟨waits_spec b.run, attempts_step W reply F P, fun a e =>
  spec_mono (Att.finish_spec W F P reply e) fun r h => by
    cases r <;> cases a <;> first | exact h | skip
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2.imp fun _ _ g => ⟨g.1, g.2.1⟩, h3.imp fun _ _ g => g.1, fun x m => (Att.forall₂_mem h2 x m).elim fun _ g => g.2.2.2,
      fun x m => (Att.forall₂_mem h3 x m).elim fun _ g => g.2.2⟩⟩
theorem sees_holds : Attempts.Sees := Att.sees
theorem attemptsLeaves_holds : Attempts.Leaves := Att.leaves

end Refine.Serac.Proof
