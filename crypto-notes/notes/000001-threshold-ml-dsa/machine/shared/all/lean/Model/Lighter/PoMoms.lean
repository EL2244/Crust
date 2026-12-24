import Model.Lighter.PoMom2
import Model.Lighter.RowsOk
import Model.Lighter.PoM65a
import Model.Lighter.PoM65b
import Model.Lighter.PoM65pa
import Model.Lighter.PoM65pb
import Model.Lighter.PoM87a
import Model.Lighter.PoM87b
import Model.Lighter.PoM44a
import Model.Lighter.PoM44b
/-! The moments of the parts. -/
namespace Lighter.Po
theorem mom65a : mom row65.p1 61 = m65a := mom_at ok65.p1 pk65a (by decide +kernel)
theorem mom65b : mom row65.p2 81 = m65b := mom_at ok65.p2 pk65b (by decide +kernel)
theorem mom65pa : mom row65p.p1 61 = m65pa := mom_at ok65p.p1 pk65pa (by decide +kernel)
theorem mom65pb : mom row65p.p2 81 = m65pb := mom_at ok65p.p2 pk65pb (by decide +kernel)
theorem mom87a : mom row87.p1 61 = m87a := mom_at ok87.p1 pk87a (by decide +kernel)
theorem mom87b : mom row87.p2 81 = m87b := mom_at ok87.p2 pk87b (by decide +kernel)
theorem mom44a : mom row44.p1 61 = m44a := mom_at ok44.p1 pk44a (by decide +kernel)
theorem mom44b : mom row44.p2 81 = m44b := mom_at ok44.p2 pk44b (by decide +kernel)
end Lighter.Po
