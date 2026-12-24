import CoordinatorBinary.SrcA
import CoordinatorBinary.SrcB0
import CoordinatorBinary.SrcB1
import CoordinatorBinary.SrcB2
import CoordinatorBinary.SrcB3
/-! The source is closed. -/
namespace Small.PhaseCoordSrc
open Threshold Threshold.Processor
open Lang

theorem ok : srcPhaseCoord.Ok := srcPhaseCoord.ok_of keys own top (all_parts 4 (by decide) fun k hk => match k, hk with
  | 0, _ => fine0 | 1, _ => fine1 | 2, _ => fine2 | 3, _ => fine3) calls inner quiet

end Small.PhaseCoordSrc
