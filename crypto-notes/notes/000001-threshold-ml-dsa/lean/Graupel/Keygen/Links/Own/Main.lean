import Graupel.Keygen.Links.Proof.Own.All
import Graupel.Keygen.Links.Proof.CommitteesTop
import Graupel.Keygen.Links.Proof.Prices
/-! # Graupel's key generation with no hand-over, and many committees: the theorems -/
namespace Graupel.Keygen.Links.Own.Main
theorem to_engine : Own.ToEngine := All.toEngine
theorem counts : Own.Counts := All.counts
theorem secure : Own.Secure := All.secure
theorem from_standard : Own.FromStandard := All.fromStandard
theorem priced : OnKem.Priced := OnKem.priced
theorem solvers : OnKem.Solvers := OnKem.solvers
theorem figures : OnKem.Figures := OnKem.figures
theorem systems : Committee.All := Committee.all_le
theorem seated : Committee.Seated := Committee.seated_eq
theorem caps : Committee.Caps := Committee.caps
theorem committees : Committee.Secure := Committee.secure
theorem committees_from_standard : Committee.FromStandard := Committee.fromStandard
end Graupel.Keygen.Links.Own.Main
