import Graupel.Proof.NoiseLawBounds
import Graupel.Proof.NoiseLawLinear
import Graupel.Proof.NoiseLawProfile
namespace Graupel.Proof.Noise.Law
theorem rules (hR : Ring) : Rules :=
  have hP := profile_held hR.2.2.1
  ⟨known, seeded, added, scaled, covered, product, imaged, hP, folded hP, down, absorbed, keyed⟩
theorem bounds (hR : Ring) : Bounds := bounds_held hR.1.2.2.1 (profile_held hR.2.2.1)
end Graupel.Proof.Noise.Law
