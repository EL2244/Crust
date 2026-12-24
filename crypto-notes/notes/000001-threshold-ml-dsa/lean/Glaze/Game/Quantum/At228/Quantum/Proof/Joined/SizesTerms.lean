import Glaze.Game.Quantum.At228.Quantum.Statement.Joined
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Sizes
import Glaze.Game.Proof.Figures.Reading
import Glaze.Game.Quantum.Proof.Sessions.Lifts
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.Proof.Joined.SizesTerms
/-! # The join with the engine: the terms of the layers in numbers -/
namespace Glaze.Game.At228.Quantum.Argument.Numbers
export Glaze.Game.Quantum.Argument.Numbers (cast_le root_le tiny)
end Glaze.Game.At228.Quantum.Argument.Numbers
set_option exponentiation.threshold 6000
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common Real JointTest _root_.Quantum
open Argument.Numbers (root_le cast_le tiny)

/-! ## The argument -/
section Argument
variable {q d h m cap : ℕ} (hq : q ≤ 2 ^ 96) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96) (hm : m ≤ 2 ^ 78) (hc : cap ≤ 2 ^ 77)
theorem proofRoot_nonneg : 0 ≤ proofRoot q d h m cap := by unfold proofRoot; positivity
theorem proofPlain_nonneg : 0 ≤ proofPlain q d h m cap := by unfold proofPlain roundLoss; positivity
include hq hd hh hm hc
end Argument

end Glaze.Game.At228.Quantum.Joining
