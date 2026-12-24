import CallerBinary.SrcA
import CallerBinary.SrcB0
import CallerBinary.SrcB1
import CallerBinary.SrcB2
import CallerBinary.SrcB3
/-! The source is closed. -/
namespace Small.ChecksSrc
open Threshold Threshold.Processor
open Lang

theorem ok : srcChecks.Ok := srcChecks.ok_of keys own top (all_parts 4 (by decide) fun k hk => match k, hk with
  | 0, _ => fine0 | 1, _ => fine1 | 2, _ => fine2 | 3, _ => fine3) calls inner quiet

end Small.ChecksSrc
