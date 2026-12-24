import Model.Lighter.PoMom2
import Model.Lighter.Ok44p
import Model.Lighter.PoM44pa
import Model.Lighter.PoM44pb
/-! The moments of the parts. -/
namespace Lighter.Po
theorem mom44pa : mom row44p.p1 61 = m44pa := mom_at ok44p.p1 pk44pa (by decide +kernel)
theorem mom44pb : mom row44p.p2 81 = m44pb := mom_at ok44p.p2 pk44pb (by decide +kernel)
end Lighter.Po
