import Refine.SeedEngine.Proof.Draw.Serves
import Refine.SeedEngine.Proof.Guarded
import Refine.SeedEngine.Proof.Guarding.Built
/-! # Guards on the plans of the builder, and calls that read no seal -/
namespace Refine.SeedEngine.Batch.Guarding
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical

theorem serves : Serves := fun P k => by
  rw [Proof.serves_eq, spec_ok, decide_eq_true_eq, Served]
  tauto
theorem refusesFirm : RefusesFirm := fun W c m f h => by
  have := SeedEngine.Proof.usize_max W
  obtain ⟨j, e, -⟩ := spec_imp_exists (Usize.add_spec (x := c.plan.rounds.len) (y := 1#usize) (by unfold rounds cap at h; simp; omega))
  simp [relay.Relay.round, program.Plan.impl.rounds, e, Guarded.is_firm (Option.isSome_iff_ne_none.1 f)]
theorem unread : Unread := fun _ => ⟨fun h => h.fit, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => by unfold pieces.Pieces.new; rfl⟩
theorem ruled : Ruled := ruled_holds
theorem built : Built := built_holds
theorem refines : Claim := ⟨serves, refusesFirm, unread, ruled, built⟩

end Refine.SeedEngine.Batch.Guarding
