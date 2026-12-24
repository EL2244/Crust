import Graupel.Proof.NoiseRingRead
namespace Graupel.Proof.Noise.RingMain

theorem reads (bounds : Bounds) : Noise.Reads := ⟨bounds, dual_held, read_held bounds⟩
end Graupel.Proof.Noise.RingMain
