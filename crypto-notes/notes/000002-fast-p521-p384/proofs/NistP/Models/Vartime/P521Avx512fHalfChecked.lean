import NistP.Models.Vartime.P521Avx512fHalfNet
import NistP.Models.Link.Kernel
/-! # P-521, AVX-512F design, variable time: the check of the model of the sum of four multiples -/
set_option maxRecDepth 100000

namespace NistP.Models.Vartime.P521Avx512f.Model
open NistP.Link NistP.Arith.Net

variable (tab : ℤ → P521.F × P521.F)

for_replay half_sound

theorem half_ok : (halfCheck.replay ids half && netOk width half.steps 8) = true := by link_replay

/-- STATUS: P-521, AVX-512F design, variable time: if the table holds the stated multiples of `G`, the function `coreHalf` gives `Z = 0` or
Jacobian coordinates of the sum that the signs describe. -/
theorem coreHalf_correct
    (ht : ∀ u w : Nat, IsAff ((2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31) : ℤ) • P521.G)
      (tab (2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31))).1
      (tab (2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31))).2)
    {a b c d xa ya xb yb : P521.F} (ha : a.val < 2 ^ 265) (hb : b.val < 2 ^ 265) (hc : c.val < 2 ^ 265)
    (hd : d.val < 2 ^ 265) {A B : P521.Point} (hA : IsAff A xa ya) (hB : IsAff B xb yb)
    (hz : (coreHalf tab [a, b, c, d, xa, ya, xb, yb]).getD 2 0 ≠ 0) :
    uncurry 3 (Rep.jac (signed a.val • A + signed b.val • B + (signed c.val + 2 ^ 265 * signed d.val) • P521.G))
      (coreHalf tab [a, b, c, d, xa, ya, xb, yb]) :=
  have h := Bool.and_eq_true_iff.1 half_ok
  half_sound.replay h.1 rfl (stages tab ht) (rel_evalNet (stage_width tab) h.2) ha hb hc hd hA hB hz

end NistP.Models.Vartime.P521Avx512f.Model
