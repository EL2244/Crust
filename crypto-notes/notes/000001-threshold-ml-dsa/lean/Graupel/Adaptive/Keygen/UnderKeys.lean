import Graupel.Adaptive.Keygen.Messages
import Graupel.Adaptive.Keygen.Proof.Wire.KeyTop
/-! # Graupel with no dealer under adaptive corruption, rounds 23 to 32 on real messages under keys: the theorems -/
namespace Graupel.Adaptive.Keygen.UnderKeys
theorem hides : Keyed.Hides := Keyed.hides
theorem costs : Keyed.Costs := Keyed.costs
theorem unforgeable : Keyed.Unforgeable := Keyed.unforgeable_of Messages.unforgeable
theorem from_standard : Keyed.FromStandard := Keyed.fromStandard_of Messages.from_standard
end Graupel.Adaptive.Keygen.UnderKeys
