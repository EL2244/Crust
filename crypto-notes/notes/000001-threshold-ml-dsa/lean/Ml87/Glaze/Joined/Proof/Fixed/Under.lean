import Ml87.Glaze.Joined.Proof.Fixed.Under0
import Ml87.Glaze.Joined.Proof.Fixed.Under1
import Ml87.Glaze.Joined.Proof.Fixed.Under2
import Ml87.Glaze.Joined.Proof.Fixed.Under3
import Ml87.Glaze.Joined.Proof.Fixed.Under4
import Ml87.Glaze.Joined.Proof.Fixed.Under5
import Ml87.Glaze.Joined.Proof.Fixed.Under6
import Ml87.Glaze.Joined.Proof.Fixed.Under7
import Ml87.Glaze.Joined.Proof.Fixed.Under8
import Ml87.Glaze.Joined.Proof.Fixed.Under9
import Ml87.Glaze.Joined.Proof.Fixed.Under10
import Ml87.Glaze.Joined.Proof.Fixed.Under11
import Ml87.Glaze.Joined.Proof.Fixed.Under12
import Ml87.Glaze.Joined.Proof.Fixed.Under13
/-! # The bounds at the variances of the lines -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under_groups : ∀ g ∈ groups, under g = true := by
  simp only [groups, List.forall_mem_cons]
  exact ⟨under0, under1, under2, under3, under4, under5, under6, under7, under8, under9, under10, under11, under12, under13, nofun⟩

end Glaze.Game.Joined.Fix
