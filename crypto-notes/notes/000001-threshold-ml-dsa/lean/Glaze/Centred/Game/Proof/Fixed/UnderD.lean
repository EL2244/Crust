import Glaze.Centred.Game.Proof.Fixed.UnderDefs
/-! # The bounds at the variances of the rows, part 4 of 5 -/
namespace Glaze.Game.Fixed.Third
set_option maxRecDepth 100000

def groupsD : List (List ℕ × List ((ℕ × ℕ) × ℕ)) := [
  ([4, 4, 5, 5, 6, 6, 7, 8, 9, 11], [((29782282032, 156), 72382515557), ((36032039424, 192), 78260956521), ((29765534496, 168), 103488300093),
    ((35981796816, 228), 199833595914), ((36015291888, 204), 105394909942)]),
  ([4, 5, 5, 5, 6, 6, 7, 9, 10], [((7669019712, 96), 345538815120)]),
  ([4, 4, 5, 5, 5, 6, 6, 7, 8, 10], [((24216262320, 60), 108800689058), ((29899514784, 72), 91371365636), ((29882767248, 84), 244955948003)]),
  ([6, 5, 5, 6, 7, 7, 9, 10], [((5389311600, 300), 138194452536)]),
  ([4, 5, 5, 5, 6, 6, 7, 8, 9, 12], [((29698544352, 216), 105699797009), ((29732039424, 192), 44609296048), ((35965049280, 240), 55802666337)])]
theorem underD : ∀ g ∈ groupsD, under g = true := by
  simp only [groupsD, List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩

end Glaze.Game.Fixed.Third
