import Graupel.Adaptive.Keygen.Proof.Wire.Guards
import Graupel.Adaptive.Keygen.Proof.Wire.Join
import Graupel.Adaptive.Keygen.Proof.Wire.Lays
import Graupel.Adaptive.Keygen.Proof.Wire.Masks
import Graupel.Adaptive.Keygen.Proof.Wire.Plants
import Graupel.Adaptive.Keygen.Proof.Wire.Starts
/-! # Graupel with no dealer under adaptive corruption, rounds 23 to 32 on real messages: the theorems -/
namespace Graupel.Adaptive.Keygen.Messages
theorem split : Wire.Splits := Wire.splits_of Wire.lays Wire.plants Wire.guards Wire.masks Wire.starts
theorem one_cell : Wire.Alone := Wire.alone_of Wire.laysAlone Wire.plants Wire.guards Wire.masks Wire.starts
theorem costs : Wire.Costs := Wire.costs
theorem unforgeable : Wire.Unforgeable := Wire.unforgeable_of split
theorem from_standard : Wire.FromStandard := Wire.fromStandard_of split
theorem figures : Wire.Figures := Wire.figures
end Graupel.Adaptive.Keygen.Messages
