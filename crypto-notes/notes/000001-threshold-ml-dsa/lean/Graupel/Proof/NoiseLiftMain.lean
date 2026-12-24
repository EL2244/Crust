import Graupel.Proof.NoiseLiftMix
import Graupel.Proof.NoiseLiftTable
import Graupel.Proof.NoiseLiftWires
namespace Graupel.Proof.Noise.Slots.Lift

theorem lifted_holds [hF : Fact First] : Lifted := lift_gives
theorem paired_holds [hF : Fact First] : Paired := signs_give
theorem wired_holds [hF : Fact First] : Wired := wires_give
theorem mixed_holds [hF : Fact First] : Mixed := nonce_gives
end Graupel.Proof.Noise.Slots.Lift
