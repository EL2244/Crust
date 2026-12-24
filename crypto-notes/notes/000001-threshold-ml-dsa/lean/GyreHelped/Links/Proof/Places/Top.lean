import GyreHelped.Links.Proof.Places.Joined
import GyreHelped.Links.Proof.Places.Counts
import GyreHelped.Links.Proof.Places.EngineCut
import GyreHelped.Links.Proof.Places.Parties
import GyreHelped.Links.Proof.Places.Rule
/-! # The solvers on fine tables: the claims -/
namespace GyreHelped.Links.Places
theorem sameKem : SameKem := sameKem_of partiesCut partiesNeat ruleCut
theorem follows : Follows := fun _ _ sl _ cap H E 𝒜 count n _ _ _ _ _ _ hp hs hc =>
  ⟨follows_pr cap H E sl hp hs engineCut partiesCut partiesNeat 𝒜 count n, bounded cap H E sl hc⟩
end GyreHelped.Links.Places
