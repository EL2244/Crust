import Graupel.Trace.Proof.All
import Graupel.Trace.Statement.Lift
/-! # An evaluator runs the circuit just if it follows the list -/
namespace Graupel.Trace
open Graupel.Proof.Noise.Slots (program)

theorem lifts : Lifted := fun _ => by
  refine ⟨fun ⟨value, good, C, bounds, fits, follows⟩ => ?_, fun ⟨value, bounds, pick, good, tested, follows⟩ => ?_⟩
  · rw [show program C = _ from funext (listed.1.1 C), ← listed.1.2] at follows
    exact ⟨value, bounds, fun α c => c.element ⟨C, α⟩, good, ⟨fun x _ => passed C x.1 fits x.2, fun _ _ _ _ h => h C⟩, follows⟩
  · obtain ⟨C, fits, same⟩ := claims.2.1.2.2 _ pick tested
    rw [← funext fun α => same α trivial, listed.1.2] at follows
    exact ⟨value, good, C, bounds, fits, follows⟩
end Graupel.Trace
