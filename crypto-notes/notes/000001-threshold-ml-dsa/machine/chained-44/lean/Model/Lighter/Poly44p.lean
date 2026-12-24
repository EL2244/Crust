import Model.Lighter.PoMain
import Model.Lighter.PoMoms44p
import Model.Lighter.PoR44pa
import Model.Lighter.PoS44pa
import Model.Lighter.PoR44pb
import Model.Lighter.PoS44pb
/-! The polynomial side of the parts. -/
namespace Lighter
open Po
theorem poly44p : Nonempty (row44p.Poly1 num44p) ∧ Nonempty (row44p.Poly2 num44p) :=
  ⟨poly_at ok44p.p1 c44pa (by decide +kernel) mom44pa coef44pa tail44pa rows44pa rest44pa sums44pa shifts44pa signs44pa,
   poly_at ok44p.p2 c44pb (by decide +kernel) mom44pb coef44pb tail44pb rows44pb rest44pb sums44pb shifts44pb signs44pb⟩
end Lighter
