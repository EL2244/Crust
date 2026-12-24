import Model.Lighter.TeMgfA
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
/-! The moment generating functions of the entries. -/
namespace Lighter
theorem Te.mgf_chk {p : Part} {L γ : Rat} (h : p.Ok L) {z K : Nat} {m : List Nat} (hm : Po.momOk' p z K m = true)
    (hz : p.zb = z ∧ 41 ≤ m.length) (hc : Te.mgfL p L γ m) : p.Mgf L γ :=
  Te.mgf_of h hz.2 (Po.mom_of h (hz.1 ▸ hm)) hc
theorem mgf65 : row65.p1.Mgf row65.L gam65 ∧ row65.p2.Mgf row65.L gam65 :=
  ⟨Te.mgf_chk ok65.p1 Po.pk65a (by decide +kernel) Te.mc65_1, Te.mgf_chk ok65.p2 Po.pk65b (by decide +kernel) Te.mc65_2⟩
theorem mgf65p : row65p.p1.Mgf row65p.L gam65p ∧ row65p.p2.Mgf row65p.L gam65p :=
  ⟨Te.mgf_chk ok65p.p1 Po.pk65pa (by decide +kernel) Te.mc65p_1, Te.mgf_chk ok65p.p2 Po.pk65pb (by decide +kernel) Te.mc65p_2⟩
theorem mgf87 : row87.p1.Mgf row87.L gam87 ∧ row87.p2.Mgf row87.L gam87 :=
  ⟨Te.mgf_chk ok87.p1 Po.pk87a (by decide +kernel) Te.mc87_1, Te.mgf_chk ok87.p2 Po.pk87b (by decide +kernel) Te.mc87_2⟩
theorem mgf44 : row44.p1.Mgf row44.L gam44 ∧ row44.p2.Mgf row44.L gam44 :=
  ⟨Te.mgf_chk ok44.p1 Po.pk44a (by decide +kernel) Te.mc44_1, Te.mgf_chk ok44.p2 Po.pk44b (by decide +kernel) Te.mc44_2⟩
end Lighter
