import Refine.MoulinMajorityFull.Proof.LinkFormStep
open MoulinMajority
namespace Refine.MoulinMajorityFull
open Shared.Games
variable {G : Setup} (H : Here G) (step : Step)
theorem staged_entry (b : Message G) (f : MoulinMajority.Field G) : (H.staged step).entry b f = H.entry b f := by cases f <;> rfl
theorem staged_size (j : Party G) (f : MoulinMajority.Field G) : entrySize (H.staged step).l j f = entrySize H.l j f := by cases f <;> rfl
@[simp] theorem staged_attempts : (H.staged step).l.attempts = H.l.attempts := rfl
end Refine.MoulinMajorityFull
