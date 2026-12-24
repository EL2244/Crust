import Glaze.Centred.Game.Proof.Fixed.UnderDefs
/-! # The bounds at the variances of the rows, part 5 of 5 -/
namespace Glaze.Game.Fixed.Third
set_option maxRecDepth 100000

def groupsE : List (List ℕ × List ((ℕ × ℕ) × ℕ)) := [
  ([6, 5, 5, 6, 6, 7, 8, 9, 12], [((7535039424, 192), 37328143074), ((8756796816, 228), 43251809339), ((8740049280, 240), 63657121657),
    ((6413017008, 168), 45144285043), ((5004228864, 144), 91458608852)]),
  ([4, 4, 5, 5, 5, 6, 7, 8, 9, 11], [((29815777104, 132), 152604555189), ((36065534496, 168), 193512488052), ((42915291888, 204), 212965280602),
    ((29799029568, 144), 230288961974)]),
  ([4, 4, 5, 5, 5, 6, 6, 7, 9, 10], [((29866019712, 96), 352822976380), ((36149272176, 108), 226537267842)]),
  ([4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 12], [((13806248464, 6), 142352064182)]),
  ([4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 9], [((14399998208, 7), 289619398837)])]
theorem underE : ∀ g ∈ groupsE, under g = true := by
  simp only [groupsE, List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩

end Glaze.Game.Fixed.Third
