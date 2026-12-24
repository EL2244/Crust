import SelfTarget.End
import SelfTarget.Crowd
import SelfTarget.Perm
import SelfTarget.ShuffleMore
/-! The theorems without a premise on the law of the maps. -/
namespace Threshold.Target
/-- **With maps that are computed from uniform tables.** -/
theorem tight_known : Tight (81 / 40) (reduce (small known)) := tight fits_known
theorem tightQ_known : TightQ (81 / 40) (reduceQ (small known)) := tightQ fits_known
/-- **With a uniform injection**, which a classical solver draws at need. -/
theorem tightU_inj : TightU factor (reduce ((inj Classical.ofNonempty (MM.univ _) (MM.univ (Slot (Fin reps)))).map fun ι => (ι, seek ι))) :=
  tightU (mixes_inj key_le_slot slot_le)
end Threshold.Target
