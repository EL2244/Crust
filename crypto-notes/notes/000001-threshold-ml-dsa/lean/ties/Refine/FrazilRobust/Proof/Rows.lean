import Refine.FrazilRobust.Proof.Rows.Dispute
import Refine.FrazilRobust.Proof.Rows.Lanes
import Refine.FrazilRobust.Proof.Rows.Dead
import Refine.FrazilRobust.Proof.Rows.Audit
import Refine.FrazilRobust.Proof.Rows.Check
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem lateCases_holds [Ext] : LateCases := fun _ S _ t j s hg _ _ hj =>
  ⟨fun x sent ψ _ _ => Shadow.dispute_spec S hg.row t j hj x sent ψ, Shadow.lanes_spec S.words hg.row t j s⟩
theorem earlyCases_holds [Ext] : EarlyCases := fun _ S _ t j _ last texts hg ht hv hs =>
  ⟨fun K lK hK => ⟨Shadow.sums_spec S.words hg.row ht hv j hs last texts K lK hK, Shadow.keys_spec S.words hg.row t j hs K lK hK⟩, Parts.steady,
    fun _ I sent => ⟨Shadow.check_spec S.words hg.row ht hs last texts I sent, fun R k => Shadow.sheet_eq I R j k sent⟩⟩
theorem deadCases_holds [Ext] : DeadCases := Shadow.deadCases
end Refine.FrazilRobust.Proof
