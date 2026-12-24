import Ml87.Glaze.Centred.Game.Proof.Fixed.UnderDefs
-- A copy of `Glaze.Centred.Game.Proof.Fixed.UnderA` at the constants of ML-DSA-87.
/-! # The bounds at the variances of the rows, part 1 of 4 -/
namespace Glaze.Game.Fixed.Third
set_option maxRecDepth 100000

def groupsA : List (List ℕ × List ((ℕ × ℕ) × ℕ)) := [
  ([4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 11], [((12099995648, 17), 67866368398), ((11024995648, 17), 120799315459)]),
  ([6, 5, 5, 6, 6, 7, 8, 10], [((4882041888, 204), 148597945955), ((6484041888, 204), 36085783608), ((5926041888, 204), 46418627308),
    ((5790291888, 204), 52756257223)]),
  ([4, 4, 5, 5, 5, 6, 6, 7, 8, 10], [((11556243600, 25), 49246772262), ((9999993600, 25), 115034207657)]),
  ([4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 12], [((11024995136, 19), 147393213572)])]
theorem underA : ∀ g ∈ groupsA, under g = true := by
  simp only [groupsA, List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩

end Glaze.Game.Fixed.Third
