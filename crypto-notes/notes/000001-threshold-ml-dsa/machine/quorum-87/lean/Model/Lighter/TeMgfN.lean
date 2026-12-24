import Model.Lighter.PoChk2
import Model.Lighter.TeMgfC
import Model.Lighter.TeMgfA
import Model.Lighter.PoMom2
import Model.Lighter.RowsOk
/-! The moment generating functions of the entries. -/
namespace Lighter
theorem Te.mgf_chk {p : Part} {L γ : Rat} (h : p.Ok L) {z K : Nat} {m : List Nat} (hm : Po.momOk' p z K m = true)
    (hz : p.zb = z ∧ 41 ≤ m.length) (hc : Te.mgfL p L γ m) : p.Mgf L γ :=
  Te.mgf_of h hz.2 (Po.mom_of h (hz.1 ▸ hm)) hc
end Lighter
