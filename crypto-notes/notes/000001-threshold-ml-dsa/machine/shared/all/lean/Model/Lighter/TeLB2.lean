import Model.Lighter.TeLB1
/-! Arcs: values between the ends are admitted. -/
namespace Lighter.TeL
theorem arc_out {w W v m m1 r : Int} (hv : 0 ≤ v ∧ v < 16291530649) (hr : 0 ≤ r ∧ r < 16291530649) (hm : m * 134217728 ≤ r ∧ r < m * 134217728 + 134217728)
    (hw : 0 < w) (hW : w + 268435456 ≤ W ∧ W ≤ 16291530649) (h1 : 0 ≤ m1 ∧ m1 < 122) (h2 : (v - m1 * 134217728) % 16291530649 < W)
    (a : w + (v + 1 - w) % 16291530649 % 134217728 ≤ (v - r) % 16291530649) (b : (v - r) % 16291530649 ≤ (v - m1 * 134217728) % 16291530649) :
    Adm w W v m := by
  unfold Adm
  have c : (min (m * 134217728 + 134217728) 16291530649 = m * 134217728 + 134217728 ∧ m ≤ 120) ∨
      (min (m * 134217728 + 134217728) 16291530649 = 16291530649 ∧ m = 121) := by omega
  have a1 := md (v - r) (by omega) (by omega)
  have a2 := md (v - m * 134217728) (by omega) (by omega)
  have a3 := md (v - min (m * 134217728 + 134217728) 16291530649 + 1) (by omega) (by omega)
  have a4 := md (v + 1 - w) (by omega) (by omega)
  have a5 := md (v - m1 * 134217728) (by omega) (by omega)
  generalize (v - r) % 16291530649 = y at *
  generalize (v - m * 134217728) % 16291530649 = up at *
  generalize (v - m1 * 134217728) % 16291530649 = tp at *
  generalize (v - min (m * 134217728 + 134217728) 16291530649 + 1) % 16291530649 = dn at *
  generalize (v + 1 - w) % 16291530649 = Y at *
  generalize min (m * 134217728 + 134217728) 16291530649 = hi at *
  have u : y + (r - m * 134217728) ≤ tp := by clear a2 a3 a4 a c; omega
  have q : Y = Y / 134217728 * 134217728 + Y % 134217728 ∧ 0 ≤ Y % 134217728 ∧ Y % 134217728 < 134217728 ∧ 0 ≤ Y / 134217728 ∧ Y / 134217728 ≤ 121 := by omega
  generalize Y / 134217728 = k at *
  generalize Y % 134217728 = o at *
  have d : w + o ≤ y - (hi - 1 - r) := by clear a2 a3 a5 u b h2; omega
  omega
end Lighter.TeL
