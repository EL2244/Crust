import Model.Lighter.PoMain
import Model.Lighter.PoMoms
import Model.Lighter.PoR65a
import Model.Lighter.PoS65a
import Model.Lighter.PoR65b
import Model.Lighter.PoS65b
import Model.Lighter.PoR65pa
import Model.Lighter.PoS65pa
import Model.Lighter.PoR65pb
import Model.Lighter.PoS65pb
import Model.Lighter.PoR87a
import Model.Lighter.PoS87a
import Model.Lighter.PoR87b
import Model.Lighter.PoS87b
import Model.Lighter.PoR44a
import Model.Lighter.PoS44a
import Model.Lighter.PoR44b
import Model.Lighter.PoS44b
/-! The polynomial side of the parts. -/
namespace Lighter
open Po
theorem poly65 : Nonempty (row65.Poly1 num65) ∧ Nonempty (row65.Poly2 num65) :=
  ⟨poly_at ok65.p1 c65a (by decide +kernel) mom65a coef65a tail65a rows65a rest65a sums65a shifts65a signs65a,
   poly_at ok65.p2 c65b (by decide +kernel) mom65b coef65b tail65b rows65b rest65b sums65b shifts65b signs65b⟩
theorem poly65p : Nonempty (row65p.Poly1 num65p) ∧ Nonempty (row65p.Poly2 num65p) :=
  ⟨poly_at ok65p.p1 c65pa (by decide +kernel) mom65pa coef65pa tail65pa rows65pa rest65pa sums65pa shifts65pa signs65pa,
   poly_at ok65p.p2 c65pb (by decide +kernel) mom65pb coef65pb tail65pb rows65pb rest65pb sums65pb shifts65pb signs65pb⟩
theorem poly87 : Nonempty (row87.Poly1 num87) ∧ Nonempty (row87.Poly2 num87) :=
  ⟨poly_at ok87.p1 c87a (by decide +kernel) mom87a coef87a tail87a rows87a rest87a sums87a shifts87a signs87a,
   poly_at ok87.p2 c87b (by decide +kernel) mom87b coef87b tail87b rows87b rest87b sums87b shifts87b signs87b⟩
theorem poly44 : Nonempty (row44.Poly1 num44) ∧ Nonempty (row44.Poly2 num44) :=
  ⟨poly_at ok44.p1 c44a (by decide +kernel) mom44a coef44a tail44a rows44a rest44a sums44a shifts44a signs44a,
   poly_at ok44.p2 c44b (by decide +kernel) mom44b coef44b tail44b rows44b rest44b sums44b shifts44b signs44b⟩
end Lighter
