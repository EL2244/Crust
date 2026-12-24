import CoordinatorBinary.BatchCoord.SrcA
import CoordinatorBinary.BatchCoord.SrcB0
import CoordinatorBinary.BatchCoord.SrcB1
import CoordinatorBinary.BatchCoord.SrcB2
import CoordinatorBinary.BatchCoord.SrcB3
/-! The source is closed. -/
namespace Small.BatchCoordSrc
open Threshold Threshold.Processor
open Lang

theorem ok : srcBatchCoord.Ok := srcBatchCoord.ok_of keys own top (all_parts 4 (by decide) fun k hk => match k, hk with
  | 0, _ => fine0 | 1, _ => fine1 | 2, _ => fine2 | 3, _ => fine3) calls inner quiet

end Small.BatchCoordSrc
