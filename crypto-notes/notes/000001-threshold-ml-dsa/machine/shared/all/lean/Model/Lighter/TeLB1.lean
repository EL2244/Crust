/-! Arcs: an admitted interval lies above the offset. -/
namespace Lighter.TeL
/-- The test of Admits on the interval number m. -/
def Adm (w W v m : Int) : Prop := w ≤ (v - min (m * 134217728 + 134217728) 16291530649 + 1) % 16291530649 ∧
  (v - min (m * 134217728 + 134217728) 16291530649 + 1) % 16291530649 ≤ (v - m * 134217728) % 16291530649 ∧ (v - m * 134217728) % 16291530649 < W
theorem md (a : Int) (h1 : -16291530649 ≤ a) (h2 : a < 16291530649) :
    (0 ≤ a ∧ a % 16291530649 = a) ∨ (a < 0 ∧ a % 16291530649 = a + 16291530649) := by omega
theorem arc_in {w W v m r : Int} (hv : 0 ≤ v ∧ v < 16291530649) (hr : 0 ≤ r ∧ r < 16291530649) (hm : m * 134217728 ≤ r ∧ r < m * 134217728 + 134217728)
    (hw : 0 < w) (hW : W ≤ 16291530649) (h : Adm w W v m) :
    w + (v + 1 - w) % 16291530649 % 134217728 ≤ (v - r) % 16291530649 ∧ (v - r) % 16291530649 ≤ (v - m * 134217728) % 16291530649 := by
  obtain ⟨h1, h2, h3⟩ := h
  have c : (min (m * 134217728 + 134217728) 16291530649 = m * 134217728 + 134217728 ∧ m ≤ 120) ∨
      (min (m * 134217728 + 134217728) 16291530649 = 16291530649 ∧ m = 121) := by omega
  have a1 := md (v - r) (by omega) (by omega)
  have a2 := md (v - m * 134217728) (by omega) (by omega)
  have a3 := md (v - min (m * 134217728 + 134217728) 16291530649 + 1) (by omega) (by omega)
  have a4 := md (v + 1 - w) (by omega) (by omega)
  generalize (v - r) % 16291530649 = y at *
  generalize (v - m * 134217728) % 16291530649 = up at *
  generalize (v - min (m * 134217728 + 134217728) 16291530649 + 1) % 16291530649 = dn at *
  generalize (v + 1 - w) % 16291530649 = Y at *
  generalize min (m * 134217728 + 134217728) 16291530649 = hi at *
  refine ⟨?_, by omega⟩
  have : w + Y % 134217728 ≤ dn := by clear a1 a2 h2 h3; omega
  omega
end Lighter.TeL
