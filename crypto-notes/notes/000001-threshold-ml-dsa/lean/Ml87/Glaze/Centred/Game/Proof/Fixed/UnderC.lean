import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderDefs
-- A copy of `Glaze.Centred.Game.Proof.Fixed.UnderC` at the constants of ML-DSA-87.
/-! # The bounds at the variances of the rows, part 3 of 4 -/
namespace Glaze.Game.Fixed.Third
set_option maxRecDepth 100000

def groupsC : List (List ℕ × List ((ℕ × ℕ) × ℕ)) := [
  ([6, 5, 5, 6, 6, 7, 8, 9, 12], [((5201032032, 156), 127781175413), ((6130282032, 156), 37001753990), ((6918291888, 204), 111221056979),
    ((5993032032, 156), 43174535473)]),
  ([6, 5, 5, 6, 6, 7, 8, 9, 11], [((8142291888, 204), 78696256863), ((7282282032, 156), 22835644861)]),
  ([4, 5, 5, 5, 6, 6, 7, 8, 9, 12], [((29715291888, 204), 68360830838), ((24082282032, 156), 45540731773)]),
  ([4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 10], [((12656246672, 13), 238117257931)])]
theorem underC : ∀ g ∈ groupsC, under g = true := by
  simp only [groupsC, List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩

end Glaze.Game.Fixed.Third
