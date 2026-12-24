import Model.Lighter.TeLB1
/-! Arcs: an admitted interval near the upper end. -/
namespace Lighter.TeL
theorem arc_top {w W v : Int} (hv : 0 ≤ v ∧ v < 16291530649) (hw : 0 < w) (hW : w + 268435456 ≤ W ∧ W ≤ 16291530649) :
    ∃ m : Nat, m < 122 ∧ Adm w W v m ∧ W - 134217728 ≤ (v - m * 134217728) % 16291530649 := by
  have a0 := md (v - (W - 134217728)) (by omega) (by omega)
  generalize (v - (W - 134217728)) % 16291530649 = r at *
  obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) * 134217728 ≤ r ∧ r < m * 134217728 + 134217728 := ⟨(r / 134217728).toNat, by omega⟩
  refine ⟨m, by omega, ?_⟩
  unfold Adm
  have c : (min ((m : Int) * 134217728 + 134217728) 16291530649 = m * 134217728 + 134217728 ∧ (m : Int) ≤ 120) ∨
      (min ((m : Int) * 134217728 + 134217728) 16291530649 = 16291530649 ∧ (m : Int) = 121) := by omega
  have a2 := md (v - m * 134217728) (by omega) (by omega)
  have a3 := md (v - min ((m : Int) * 134217728 + 134217728) 16291530649 + 1) (by omega) (by omega)
  generalize (v - m * 134217728) % 16291530649 = up at *
  generalize (v - min ((m : Int) * 134217728 + 134217728) 16291530649 + 1) % 16291530649 = dn at *
  generalize min ((m : Int) * 134217728 + 134217728) 16291530649 = hi at *
  omega
end Lighter.TeL
