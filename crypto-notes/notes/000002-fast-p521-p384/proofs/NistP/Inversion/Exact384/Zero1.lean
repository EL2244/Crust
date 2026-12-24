import NistP.Inversion.Tree

/-! Part 1 of 3 of the search for 384-bit inputs with `g ≠ 0` after 884 half-delta steps. -/
namespace NistP.Inversion.Exact384

theorem zero1 : Tree.checkBits {} halfDelta 384 884 1 8 3 1 = true := by native_decide

end NistP.Inversion.Exact384
