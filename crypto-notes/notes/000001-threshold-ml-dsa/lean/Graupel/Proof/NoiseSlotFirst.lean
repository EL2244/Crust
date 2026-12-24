import Graupel.Proof.NoiseSlotLift
import Graupel.Proof.NoiseSlotLook
import Graupel.Proof.NoiseSlotRead
import Graupel.Proof.NoiseSlotSbar
namespace Graupel.Proof.Noise.Slots

theorem first (hA : Autos) : First :=
  ⟨⟨maps, lies_over, apart, onto, named, moves_held hA⟩, ⟨cells, looks, signs, tables⟩,
    inverse_held, times_held, some_held, single_held, all_held, sbar_held⟩
end Graupel.Proof.Noise.Slots
