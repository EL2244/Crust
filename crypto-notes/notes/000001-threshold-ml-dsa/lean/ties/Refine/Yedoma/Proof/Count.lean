import Refine.Yedoma.Proof.Count.Table
import Refine.Yedoma.Proof.Count.Calls
import Refine.Yedoma.Proof.Count.Model
/-! # The claims on tables and the count -/
namespace Refine.Yedoma.Proof

theorem tables : Tables := fun v hv => table_spec v hv
theorem countCalls : CountCalls := ⟨fun u w e hu => hints_spec u w e hu, fun v w e R most hv hR he hw =>
  ⟨count_spec v w e R most hv hR he hw, fun sure doubt m hd hm hs => band_spec v w e R doubt m sure most hv he hw hd hm hs⟩⟩
theorem countsAsModel : CountsAsModel :=
  ⟨fun u e w _ _ => hinted_iff u e w (by simp only [ExactSeeds.G]; omega) (by simp only [ExactSeeds.G]; omega),
    fun R w1 e V => ⟨tally_model R w1 e V, banded_model R w1 e V⟩⟩

end Refine.Yedoma.Proof
