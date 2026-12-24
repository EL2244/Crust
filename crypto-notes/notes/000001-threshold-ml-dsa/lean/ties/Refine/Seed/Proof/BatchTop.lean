import Refine.Seed.Proof.BatchTop.Small
import Refine.Seed.Proof.BatchTop.Ext
import Refine.Seed.Proof.BatchTop.Bounds
import Refine.Seed.Proof.BatchTop.OnCode

/-! # The keys phase's bounds on the code's game -/

namespace Refine.Seed.BatchTop.Proof

open Refine.Seed.BatchTop

theorem claim : Claim := ⟨ext_exists, frame_fits, frame_coded, code_is_machine, carries, rare_bound, seldom, on_code, costs, bounds, small⟩

end Refine.Seed.BatchTop.Proof
