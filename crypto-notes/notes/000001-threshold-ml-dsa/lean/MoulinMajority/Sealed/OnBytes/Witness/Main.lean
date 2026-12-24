import MoulinMajority.Sealed.OnBytes.Witness.Control
import MoulinMajority.Sealed.OnBytes.Witness.Wins
import MoulinMajority.Sealed.OnBytes.Witness.Falls
/-! # The witnesses and the controls for the sealed game on bytes -/
namespace MoulinMajority.Sealed.OnBytes.Witness
theorem met : Met := OnBytes.met
theorem roomy : Roomy := OnBytes.roomy
theorem roomyQuantum : RoomyQuantum := OnBytes.roomyQuantum
theorem needsSum : NeedsSum := OnBytes.needsSum
theorem wins : Wins := OnBytes.wins
theorem secret_falls : SecretFalls := OnBytes.secretFalls
end MoulinMajority.Sealed.OnBytes.Witness
