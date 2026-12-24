import Refine.Serac.Proof.Order
import Refine.Serac.Proof.View
import Refine.Serac.Proof.Dealer
import Refine.Serac.Proof.Cells
/-! # The claims on profiles, orders, views, keys, dealing, noise and cells, joined -/
namespace Refine.Serac.Proof

theorem ground_holds [serac.Ext] : (Rows ∧ Crews ∧ InBounds ∧ Orders) ∧ (OnLimits ∧ OnViews ∧ Windows) ∧
    (Groups ∧ Vectors ∧ Shares ∧ AdmitsKeys ∧ Tests) ∧ (Deals ∧ TakesString) ∧ Noises ∧ Cells ∧ Verdicts :=
  ⟨⟨rows_holds, crews_holds, inBounds_holds, orders_holds⟩, ⟨onLimits_holds, onViews_holds, windows_holds⟩,
    ⟨groups_holds, vectors_holds, shares_holds, admitsKeys_holds, tests_holds⟩, ⟨deals_holds, takesString_holds⟩, noises_holds, cells_holds,
    verdicts_holds⟩

end Refine.Serac.Proof
