import Refine.ChainBoard.Proof.Authored

/-! # Each entry of a block that passes is signed: the claim -/

namespace Refine.ChainBoard

theorem authored [chain_prepared.Ext] : Authored := Proof.authored

end Refine.ChainBoard
