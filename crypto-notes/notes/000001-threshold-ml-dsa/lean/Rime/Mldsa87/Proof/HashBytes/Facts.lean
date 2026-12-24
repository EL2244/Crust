import Rime.Mldsa87.Proof.HashBytes.DigitLaw
import Rime.Mldsa87.Proof.HashBytes.OffsetLaw
import Rime.Mldsa87.Proof.HashBytes.ShortOffsets
noncomputable section
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common
theorem plain_law {A : Type} (p : PMF A) : (p.bind fun a => (unif Unit).map fun _ => a) = p :=
  (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
attribute [local irreducible] plantOffset count words offsetOf in
theorem sound {ρ : Row} (W : World ρ.n) (h : Bases ρ) : (flows ρ W).Sound (1 / 2 ^ 600) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · cases x
    case digits => exact digits_law h
    case offset => exact offset_law
    all_goals exact plain_law _
  · cases x
    case digits => exact digits_back h
    case offset => exact fun y z n => offset_back y z n
    all_goals exact fun _ _ _ => rfl
  · cases x
    case digits => exact digits_rare h
    case offset => exact offsets_rare
    all_goals exact (MeasureTheory.measure_empty (μ := PMF.toOuterMeasure _)).trans_le zero_le
theorem facts : Facts := ⟨spread_weight, fun _ W h => ⟨sound W h, (sound W h).near⟩⟩
end Rime.Mldsa87.Streamed
