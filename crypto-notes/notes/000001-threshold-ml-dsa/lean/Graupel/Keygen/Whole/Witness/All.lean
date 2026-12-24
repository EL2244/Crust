import Graupel.Keygen.Whole.Witness.Further
/-! # Graupel with no dealer: the witnesses and controls, proved -/
namespace Graupel.Keygen.Whole.Control
theorem witnesses : Witnesses := ⟨same, Relay.ends, Rate.often, Relay.truly, Relay.won⟩
theorem controls : Controls :=
  ⟨Rate.often, Relay.noCheck, Relay.noCoins, Relay.noOwnList, Relay.noSecrets, Relay.noMasks, Relay.noBits⟩
end Graupel.Keygen.Whole.Control
