import Glaze.Finer.Game.Proof.UniformReals
-- A copy of `Glaze.Game.UniformReals.Main` for cells of 11 bits and more signers.
/-! # Glaze: MLWE with continuous errors beside the form with uniform reals -/
namespace Glaze.Game.UniformReals.Main

theorem near : Near := UniformReals.near
theorem floor : Floor := UniformReals.floor
theorem solved : Solved := UniformReals.solved

end Glaze.Game.UniformReals.Main
