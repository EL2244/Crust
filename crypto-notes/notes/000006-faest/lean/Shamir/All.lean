import Shamir.Protocol.Main
import Shamir.Protocol.Pins
import Shamir.Protocol.WorldPins
import Shamir.Protocol.CompleteMain
import Shamir.Protocol.Concrete
import Shamir.Protocol.Sanity
import Shamir.Protocol.SanityBroken
import Shamir.Protocol.Settings
import Shamir.Protocol.Packed
import Shamir.Scheme.Main
import Shamir.EndToEnd.All
import Shamir.EndToEnd.PinsBound
import Shamir.EndToEnd.Counters
import Shamir.EndToEnd.Witnesses
import Shamir.EndToEnd.DeploymentPins
namespace Faest.Shamir

theorem secureShamir : SecureShamir := secureShamir_of secure

theorem finishes : Finishes :=
  have value := valueStep Rep3.Three.checkStep
  finishes_from value (agreeStep value orderStep extractStep) setupStep (coupleStep offsetStep value orderStep)

theorem rarelyStops : RarelyStops :=
  have value := valueStep Rep3.Three.checkStep
  rarelyStops_from offsetStep value (agreeStep value orderStep extractStep) setupStep (coupleStep offsetStep value orderStep)

end Faest.Shamir
