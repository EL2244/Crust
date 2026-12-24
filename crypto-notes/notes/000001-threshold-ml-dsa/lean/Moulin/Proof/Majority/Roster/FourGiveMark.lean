import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Roster.FourPlan
noncomputable section
namespace Moulin.Engine.Maj.Marked
open Classical Finset
open scoped ENNReal
variable {G : Setup}

theorem curved_congr {ι : Type} {r : ℕ} {k : ι → Fp} {x x' : Party G → ι → Fp} (h : ∀ j ∈ G.on r \ G.C, x j = x' j) :
    Curved r k x ↔ Curved r k x' :=
  forall_congr' fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun j hj => by rw [h j hj]))
end Moulin.Engine.Maj.Marked
