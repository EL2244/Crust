import NistP.Models.Portable.Certified
import NistP.Scalar.CombData.P384PortableBase
import NistP.Scalar.CombData.P521PortableBase
/-! # The schedule files of the portable design -/
namespace NistP.Models.Portable
open Sched

/-- STATUS: The layouts of `[k]G` in the model of the portable design are the schedule files `p384_portable_base` and
`p521_portable_base`. -/
theorem schedule_files : shape384.schedule = p384_portable_base ∧ shape521.schedule = p521_portable_base := by
  decide +kernel

end NistP.Models.Portable
