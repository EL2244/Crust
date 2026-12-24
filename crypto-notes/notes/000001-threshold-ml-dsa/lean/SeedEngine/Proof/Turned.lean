import SeedEngine.Proof.TurnedTree
import SeedEngine.Proof.BranchFolds

/-! # The coins of a whole batch, for trees with the low bit first -/
namespace SeedEngine.Proof
open Classical

theorem turnedHashed : TurnedHashed := fun _ _ _ _ _ _ F ok L P Q hQ => Branch.branched_of_le (Wins := Branch.Free F)
  (Proves := fun x g t p => Turn.Free (L.leaves x g t p) (L.depth x p) (L.first x g t p) (L.mask x g p))
  (fun x g => Branch.rarely_mono (Branch.rarely_free groups levelSound ok x g) (le_max_left _ _))
  (fun _ _ _ _ => Branch.rarely_mono (Turn.rarely_free ..) (le_max_right _ _))
  (fun _ _ _ => Branch.free_of_fooled ok) (fun _ _ _ _ _ => Turn.free_of_fooled L) P Q hQ

end SeedEngine.Proof
