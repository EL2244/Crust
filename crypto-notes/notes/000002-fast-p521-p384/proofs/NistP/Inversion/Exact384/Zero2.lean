import NistP.Inversion.Tree

/-! Part 2 of 3 of the search for 384-bit inputs with `g ≠ 0` after 884 half-delta steps. -/
namespace NistP.Inversion.Exact384

theorem zero2 : Tree.checkBits {} halfDelta 384 884 1 8 3 2 = true := by native_decide

end NistP.Inversion.Exact384
