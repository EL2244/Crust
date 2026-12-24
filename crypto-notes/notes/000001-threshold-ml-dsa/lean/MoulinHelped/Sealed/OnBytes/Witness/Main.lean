import MoulinHelped.Sealed.OnBytes.Witness.Control
import MoulinHelped.Sealed.OnBytes.Witness.Wins
import MoulinHelped.Sealed.OnBytes.Witness.Falls
import MoulinHelped.Sealed.OnBytes.Witness.Forks
import MoulinHelped.Sealed.OnBytes.Witness.Roles
/-! # The witnesses and the controls for the sealed game of helped Moulin on bytes -/
namespace MoulinHelped.Sealed.OnBytes.Witness
theorem met : Met := OnBytes.met
theorem roomy : Roomy := OnBytes.roomy
theorem runsCost : RunsCost := OnBytes.runsCost
theorem roomyQuantum : RoomyQuantum := OnBytes.roomyQuantum
theorem needsSum : NeedsSum := OnBytes.needsSum
theorem needsVerdict : NeedsVerdict := OnBytes.needsVerdict
theorem erases : Erases := OnBytes.erases
theorem complains : Complains := OnBytes.complains
theorem roles : Roles := Role.roles
theorem pads_cancel : Cancel := Role.cancels
theorem wins : Wins := OnBytes.wins
theorem forks : Forks := Fork.forks
theorem helper_forks : HelperForks := Fork.helperForks
theorem secret_falls : SecretFalls := OnBytes.secretFalls
end MoulinHelped.Sealed.OnBytes.Witness
