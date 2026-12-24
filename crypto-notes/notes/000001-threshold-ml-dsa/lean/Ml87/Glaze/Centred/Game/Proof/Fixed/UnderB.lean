import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderDefs
-- A copy of `Glaze.Centred.Game.Proof.Fixed.UnderB` at the constants of ML-DSA-87.
/-! # The bounds at the variances of the rows, part 2 of 4 -/
namespace Glaze.Game.Fixed.Third
set_option maxRecDepth 100000

def groupsB : List (List ℕ × List ((ℕ × ℕ) × ℕ)) := [
  ([4, 5, 5, 5, 6, 6, 7, 8, 10], [((24015291888, 204), 54258790062), ((18915291888, 204), 211447630102)]),
  ([4, 4, 5, 5, 6, 6, 7, 8, 9, 11], [((29782282032, 156), 72382515557)]),
  ([4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10], [((13224996672, 13), 335404098981)]),
  ([6, 5, 5, 6, 7, 8, 9, 11], [((4502061600, 300), 97551073435)])]
theorem underB : ∀ g ∈ groupsB, under g = true := by
  simp only [groupsB, List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩

end Glaze.Game.Fixed.Third
