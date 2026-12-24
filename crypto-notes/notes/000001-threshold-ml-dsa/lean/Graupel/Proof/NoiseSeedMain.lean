import Graupel.Proof.NoiseSeedLook
import Graupel.Proof.NoiseSeedSum
namespace Graupel.Proof.Noise.Slots

theorem inputs_held [Fact First] : Inputs := Seed.phases
theorem looked_held [Fact First] : Looked := Seed.looked
end Graupel.Proof.Noise.Slots
