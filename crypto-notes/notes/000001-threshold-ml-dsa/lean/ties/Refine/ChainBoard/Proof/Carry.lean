import Refine.ChainBoard.Proof.Simulate
import Refine.ChainBoard.Proof.CarryClaims

/-! # The model's claims on the boards of a run -/

namespace Refine.ChainBoard.Proof
open Spec

theorem holders : Holders := @Carry.holders ⟨simulates⟩

theorem counts : Counts := @Carry.counts ⟨simulates⟩

theorem supplied : Supplied := @Carry.supplied ⟨simulates⟩

theorem windows : Windows := @Carry.windows ⟨simulates⟩

end Refine.ChainBoard.Proof
