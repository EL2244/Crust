import Model.Lighter.PoMom2
import Model.Lighter.Ok87p
import Model.Lighter.PoM87pa
import Model.Lighter.PoM87pb
/-! The moments of the parts. -/
namespace Lighter.Po
theorem mom87pa : mom row87p.p1 61 = m87pa := mom_at ok87p.p1 pk87pa (by decide +kernel)
theorem mom87pb : mom row87p.p2 81 = m87pb := mom_at ok87p.p2 pk87pb (by decide +kernel)
end Lighter.Po
