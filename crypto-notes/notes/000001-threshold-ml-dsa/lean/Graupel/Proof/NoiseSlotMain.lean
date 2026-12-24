import Graupel.Proof.NoiseExactSpec
import Graupel.Proof.NoiseHeadWitRun
import Graupel.Proof.NoiseSlotJoin
import Graupel.Proof.RowsField
namespace Graupel.Proof.Noise.Slots

theorem computed [Fact First] (hP : Pieces) : Computed := fun C hC K Z dS => planned hP K Z dS C hC
theorem chosen [Fact First] : Chosen := Outs.exists_fits
end Graupel.Proof.Noise.Slots
