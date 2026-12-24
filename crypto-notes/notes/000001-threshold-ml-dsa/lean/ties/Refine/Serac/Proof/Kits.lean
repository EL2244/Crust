import Refine.Serac.Proof.Kits.Step
import Refine.Serac.Proof.Kits.Pass
/-! # A pool of kits -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical

theorem kitsSteps_holds [X : serac.Ext] : Kits.Steps := fun W sh b reply hp hb => by
  refine ⟨waits_spec _, fun k a e => Kits.step_spec hp hb e, fun a e => ?_⟩
  unfold kits.Batch.finish
  rcases pass_cases e with ⟨err, s, f, rfl⟩ | ⟨d, s, z, f, g, rfl⟩ <;> rw [f]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, Matches]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, pair_eq]
  step as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun t : Usize => t.val = tagging sh.group.profile) ?_ fun t ht => ?_
  · have := hb.sets.2.2.2
    unfold tagging
    split at this <;> rename_i kind
    · rw [if_neg (by simp_all [List.isEmpty_iff]; intro h; simp [h] at this), if_pos kind]; exact .ret rfl
    · rw [if_pos (by simp_all [List.isEmpty_iff]), if_neg kind]; exact .ret rfl
  obtain ⟨y, ey, blinds, made⟩ := Kits.made_spec W (b := ⟨s, b.layout⟩) hp hb g t ht
  step with made as ⟨v, v1, v2⟩
  refine spec_bind blinds fun x hx => .ret ?_
  rw [ey]
  exact ⟨rfl, v1, hx, v2⟩

end Refine.Serac.Proof
