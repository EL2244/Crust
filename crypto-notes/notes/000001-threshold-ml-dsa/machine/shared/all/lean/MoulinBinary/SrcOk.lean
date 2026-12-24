import MoulinBinary.SrcA
import MoulinBinary.SrcB0
import MoulinBinary.SrcB1
import MoulinBinary.SrcB2
import MoulinBinary.SrcB3
/-! The source is closed. -/
namespace Small.MoulinSrc
open Threshold Threshold.Processor
open Lang

theorem ok : srcMoulin.Ok := srcMoulin.ok_of keys own top (all_parts 4 (by decide) fun k hk => match k, hk with
  | 0, _ => fine0 | 1, _ => fine1 | 2, _ => fine2 | 3, _ => fine3) calls inner quiet

end Small.MoulinSrc
