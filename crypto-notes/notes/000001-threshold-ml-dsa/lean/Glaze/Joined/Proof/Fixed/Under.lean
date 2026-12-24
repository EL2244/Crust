import Glaze.Centred.Game.Proof.Fixed.UnderDefs
/-! # The bounds at the variances of the lines -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def groups : List (List ℕ × List ((ℕ × ℕ) × ℕ)) := [
  ([4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 10], [((13806248208, 7), 174646897528)]),
  ([4, 4, 5, 5, 5, 6, 6, 7, 8, 10], [((36182767248, 84), 73445968193)]),
  ([4, 5, 5, 5, 6, 6, 7, 8, 10], [((8630767248, 84), 114018564915)]),
  ([4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10], [((16899996672, 13), 267258377626)]),
  ([4, 4, 5, 5, 5, 6, 7, 7, 9, 10], [((42982282032, 156), 195599243656)]),
  ([6, 5, 5, 5, 6, 7, 7, 9, 10], [((10225282032, 156), 259604591951)]),
  ([4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10], [((18224995648, 17), 229809308250)]),
  ([4, 4, 5, 5, 5, 6, 7, 8, 9, 11], [((42915291888, 204), 212965280602)]),
  ([6, 5, 5, 5, 6, 7, 8, 9, 11], [((11247291888, 204), 136171418168)]),
  ([4, 4, 4, 5, 5, 6, 6, 7, 8, 9, 12], [((15624993600, 25), 99211806685)]),
  ([4, 5, 5, 5, 6, 6, 7, 8, 10], [((35881311600, 300), 56820158530)]),
  ([6, 5, 5, 6, 6, 7, 8, 10], [((9328311600, 300), 39350617814)])]
theorem under_groups : ∀ g ∈ groups, under g = true := by
  simp only [groups, List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩

end Glaze.Game.Joined.Fix
