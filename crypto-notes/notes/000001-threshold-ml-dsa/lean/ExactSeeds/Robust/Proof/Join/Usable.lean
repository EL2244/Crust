import ExactSeeds.Robust.Proof.Join.UsableHost
import ExactSeeds.Robust.Proof.Join.UsableGrows
import ExactSeeds.Robust.Proof.Join.UsableStarts
/-! # Memories stay usable, and marks stay -/
namespace ExactSeeds.Robust.Join.Proof

theorem usableStays : UsableStays := fun _ _ _ _ _ _ _ _ _ c st _ _ u k =>
  ExactSeeds.Proof.leaves_mono (host_moved c st) fun _ m => m.usable (fun j => (u j).1) k
theorem marksStay : MarksStay := marks_stay
theorem stays_of (tidy : TidyStays) : Stays := bad_stays tidy
theorem starts : Starts := starts_hold
end ExactSeeds.Robust.Join.Proof
