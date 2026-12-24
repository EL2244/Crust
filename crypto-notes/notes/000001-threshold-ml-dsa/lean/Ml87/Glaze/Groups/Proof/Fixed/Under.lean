import Ml87.Glaze.Joined.Proof.Fixed.Under
import Ml87.Glaze.Groups.Proof.Fixed.Further0
import Ml87.Glaze.Groups.Proof.Fixed.Further1
import Ml87.Glaze.Groups.Proof.Fixed.Further2
import Ml87.Glaze.Groups.Proof.Fixed.Further3
import Ml87.Glaze.Groups.Proof.Fixed.Further4
import Ml87.Glaze.Groups.Proof.Fixed.Further5
import Ml87.Glaze.Groups.Proof.Fixed.Further6
import Ml87.Glaze.Groups.Proof.Fixed.Further7
import Ml87.Glaze.Groups.Proof.Fixed.Further8
import Ml87.Glaze.Groups.Proof.Fixed.Further9
import Ml87.Glaze.Groups.Proof.Fixed.Further10
import Ml87.Glaze.Groups.Proof.Fixed.Further11
/-! # The bounds at the further variances of these lines -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under_further : ∀ g ∈ further, under g = true := by
  simp only [further, List.forall_mem_cons]
  exact ⟨further0, further1, further2, further3, further4, further5, further6, further7, further8, further9, further10, further11, nofun⟩
theorem under_both : ∀ g ∈ groups ++ further, under g = true := fun g h => (List.mem_append.1 h).elim (under_groups g) (under_further g)

end Glaze.Game.Joined.Fix
