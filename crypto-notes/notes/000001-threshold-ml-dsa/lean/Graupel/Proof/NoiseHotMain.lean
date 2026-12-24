import Graupel.Proof.NoiseHotSpelt
import Graupel.Proof.NoiseHotVector
namespace Graupel.Proof.Noise.Slots
theorem hot [Fact First] : Hot := OneHot.gives_hot
theorem spelt [Fact First] : Spelt := OneHot.gives_spelt
end Graupel.Proof.Noise.Slots
