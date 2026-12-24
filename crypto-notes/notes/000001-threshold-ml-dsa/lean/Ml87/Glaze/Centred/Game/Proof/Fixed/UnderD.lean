import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderDefs
-- A copy of `Glaze.Centred.Game.Proof.Fixed.UnderD` at the constants of ML-DSA-87.
/-! # The bounds at the variances of the rows, part 4 of 4 -/
namespace Glaze.Game.Fixed.Third
set_option maxRecDepth 100000

def groupsD : List (List ℕ × List ((ℕ × ℕ) × ℕ)) := [
  ([6, 5, 5, 6, 7, 7, 9, 10], [((5128311600, 300), 194636674995), ((4244796816, 228), 108996586327)]),
  ([4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 11], [((11024996672, 13), 187155169746), ((12099996672, 13), 120732768602), ((14399995648, 17), 188235955395)]),
  ([6, 5, 5, 6, 6, 7, 8, 9], [((6627291888, 204), 162224710462)]),
  ([4, 5, 5, 5, 6, 6, 7, 9, 10], [((23881311600, 300), 352688814019)])]
theorem underD : ∀ g ∈ groupsD, under g = true := by
  simp only [groupsD, List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩

end Glaze.Game.Fixed.Third
