import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.Small.Weights
import Refine.SeedEngine.Proof.Small.Scaled
/-! # The field E -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

theorem inE_holds : InE := ⟨of_spec, fun e _ h => ⟨powers_spec e h,
  fun a _ ha => ⟨double_spec e a h ha, inverseE_spec e a h ha, fun b _ hb => mulE_spec e a b h ha hb, embedK_spec e a h ha,
    fun n U j hn hU hj hj' => ⟨phiE_spec n e U j a h ha hn hU hj hj', lagrange_atE_spec n e U j a h ha hn hU hj hj',
      lagrangeE_spec n e U j h hn hU hj hj'⟩,
    fun out v w ho hv => add_scaled_spec e out v w a h ha ho hv⟩,
  fun z n planes w i hz h1 hn hl hi => pack_spec z n planes w i h.1 hz h1 hn hl hi⟩⟩

end Refine.SeedEngine.Proof
