import Graupel.Keygen.Links.Witness.Splits
import Graupel.Keygen.Links.Witness.Pads
/-! # Rounds 23 to 32 on real messages: the witnesses and the controls, proved -/
namespace Graupel.Keygen.Links.Witness
theorem same : Control.Same := Relay.same
theorem ends : Control.Ends := Relay.ends
theorem won : Control.Won := Relay.won
theorem noEchoes : Control.NoEchoes := Relay.noEchoes
theorem noPads : Control.NoPads := Relay.noPads
end Graupel.Keygen.Links.Witness
