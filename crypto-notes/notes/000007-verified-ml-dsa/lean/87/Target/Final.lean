import Target.End
import Target.ShuffleMore
/-! The theorems without a premise on the law of the maps. -/
namespace MlDsa.Target
/-- **With maps that are computed from uniform tables.** -/
theorem tight_known : Tight (81 / 40) (reduce (small known)) := tight fits_known
theorem tightQ_known : TightQ (81 / 40) (reduceQ (small known)) := tightQ fits_known
end MlDsa.Target
