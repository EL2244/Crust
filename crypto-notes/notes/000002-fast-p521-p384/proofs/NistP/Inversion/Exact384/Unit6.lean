import NistP.Inversion.Tree

/-! Part 6 of 7 of the search for 384-bit inputs with `g ≠ 0` and `|f| ≥ 3` after 882 half-delta steps. -/
namespace NistP.Inversion.Exact384

theorem unit6 : Tree.checkBits {} halfDelta 384 882 3 8 7 6 = true := by native_decide

end NistP.Inversion.Exact384
