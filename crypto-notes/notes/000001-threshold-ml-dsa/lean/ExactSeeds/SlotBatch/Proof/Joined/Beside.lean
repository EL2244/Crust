import ExactSeeds.SlotBatch.Proof.Joined.PartBeside
import ExactSeeds.SlotBatch.Proof.Joined.Signs
/-! # Honest parties sign beside corrupt ones that follow the code -/
namespace ExactSeeds.SlotBatch.Joined.Proof

theorem signsBeside : SignsBeside := fun H Γ G J C a s x lead salt k k' n f g X h1 h2 keeps => by
  obtain rfl := length_of_fits X
  exact looped_whole (x := x) h1 h2 X.sizes.2.1 ▸
    signsPartBeside H Γ G J C a s x lead salt _ _ _ k' n f g (takes_of_fits X) h1 h2 keeps
end ExactSeeds.SlotBatch.Joined.Proof
