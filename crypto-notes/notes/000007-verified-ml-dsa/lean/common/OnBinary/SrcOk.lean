import OnBinary.SrcA
import OnBinary.SrcB
/-! The source is closed. -/
open MlDsa MlDsa.Processor
namespace Small.BinSrc
open Lang

theorem ok : srcBin.Ok := srcBin.ok_of keys own top (all_parts 2 (by decide) fun k hk => match k, hk with | 0, _ => fine0 | 1, _ => fine1)
  calls inner quiet

end Small.BinSrc
