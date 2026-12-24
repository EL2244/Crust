import Refine.Graupel.Main
import Refine.Graupel.Witness.Release
/-! # The crate graupel at a true release: the theorems of Statement.Release -/
namespace Refine.Graupel.Main
theorem carried_at_release : CarriedAtRelease := carriedAtRelease_of parties
theorem unforgeable_at_release : UnforgeableAtRelease := unforgeableAtRelease_of parties
theorem from_standard_at_release : FromStandardAtRelease := fromStandardAtRelease_of parties
theorem counts_at_release : CountsAtRelease := countsAtRelease parties
theorem reads_at_release : ReadsAtRelease := readsAtRelease
theorem clear_at_release : ClearAtRelease := clearAtRelease
theorem clear_met : ClearMet := Witness.clearMet
theorem record_stands : RecordStands := recordStands parties
theorem record_filled : Filled := Witness.filled
theorem both_ways_at_release : BothWays := Witness.bothWays
theorem later_at_release : LaterAtRelease := fun D => ⟨laterAtRelease D, let ⟨A, a, b⟩ := Witness.winnable D .answered
  ⟨A, a, fun O => le_antisymm (Common.Env.pr_le_one _ _) ((b O).ge.trans (laterAtRelease D ∅ A O))⟩⟩
theorem decides_at_release : DecidesAtRelease := Witness.decides
end Refine.Graupel.Main
