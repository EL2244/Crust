import Refine.Serac.Proof.Nonces.Step
import Refine.Serac.Proof.Nonces.Pass
/-! # A batch of nonces -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical

theorem noncesSteps_holds [X : serac.Ext] : Nonces.Steps := fun W sh b reply hs hb => by
  refine ⟨waits_spec _, fun k a e => Nonces.step_spec hs hb e, fun a e => ?_⟩
  unfold nonces.Batch.finish
  rcases pass_cases e with ⟨err, s, f, rfl⟩ | ⟨d, s, z, f, g, rfl⟩ <;> rw [f]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, Matches]
  obtain ⟨y, ey, made⟩ := Nonces.made_spec W (b := ⟨s, b.layout⟩) hs hb g
  obtain ⟨v, ev, hv⟩ := spec_imp_exists made
  simpa [core.result.Result.Insts.CoreOpsTry.branch, ev, ey, Matches, Except.map] using hv

end Refine.Serac.Proof
