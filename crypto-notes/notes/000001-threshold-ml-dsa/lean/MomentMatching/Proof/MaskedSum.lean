import MomentMatching.Proof.Assembly
import MomentMatching.Proof.Sandwich
/-! # The masked sum -/

namespace MomentMatching.Proof

theorem distPOff_holds : DistPOff := by
  intro ι G κ _ _ _ _ _ _ Ab σ ϖ ε B η ψ E C x s o θ' w h Z hZ
  exact distP_off h w Z hZ

theorem release_of_sand (hSand : Sandwich) : MaskedSumForm :=
  release_of hSand second_holds tail_holds dampE_holds pointE_holds psiT_holds distPOff_holds
theorem sand_holds : Sandwich := sand_of_fin sandFin_holds
theorem maskedSum_holds : MaskedSumForm := release_of_sand sand_holds

end MomentMatching.Proof
