import Refine.RimeWider.Main
import Refine.RimeWiderBound.Proof.All
import Refine.RimeWiderBound.Witness.Runs
/-! # The bound sessions of the crate rime-wider compute their specification -/
namespace Refine.RimeWiderBound.Main
open RimeWider RimeWider.Bound

theorem refines : Bound.Refines := Bound.Proof.refines
theorem hashes : Bound.Bodies := Bound.Proof.bodies
theorem verifies : Bound.Verifies := Bound.verifies_of refines RimeWider.Main.hashes hashes
theorem shares : Shares := fun _ _ _ => rfl
theorem uncovers : Uncovers := Bound.uncovers
theorem fit : Bound.Matches := Bound.fit
theorem gated : Gated := Bound.gated
theorem apart : Apart := Bound.apart
theorem rampRuns : Bound.SessionRuns 1 := Bound.Witness.session_runs refines Witness.calm_seven Witness.seven_mem rfl
theorem groupsRun : Bound.SessionRuns 2 := Bound.Witness.session_runs refines Witness.calm_three Witness.three_mem rfl
theorem keysRun : Bound.KeysRun := Bound.Witness.keys_run refines Witness.calm_seven Witness.seven_mem
theorem decides : Bound.Decides := Bound.Witness.decides_at (S := Finset.Icc 1 7) Witness.calm_seven ⟨by decide, by decide⟩ (by decide)

end Refine.RimeWiderBound.Main
