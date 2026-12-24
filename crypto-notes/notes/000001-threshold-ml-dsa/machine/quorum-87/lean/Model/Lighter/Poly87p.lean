import Model.Lighter.PoMain
import Model.Lighter.PoMoms87p
import Model.Lighter.PoR87pa
import Model.Lighter.PoS87pa
import Model.Lighter.PoR87pb
import Model.Lighter.PoS87pb
/-! The polynomial side of the parts. -/
namespace Lighter
open Po
theorem poly87p : Nonempty (row87p.Poly1 num87p) ∧ Nonempty (row87p.Poly2 num87p) :=
  ⟨poly_at ok87p.p1 c87pa (by decide +kernel) mom87pa coef87pa tail87pa rows87pa rest87pa sums87pa shifts87pa signs87pa,
   poly_at ok87p.p2 c87pb (by decide +kernel) mom87pb coef87pb tail87pb rows87pb rest87pb sums87pb shifts87pb signs87pb⟩
end Lighter
