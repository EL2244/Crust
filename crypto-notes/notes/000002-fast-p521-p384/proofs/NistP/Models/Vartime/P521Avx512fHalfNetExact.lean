import NistP.Models.Vartime.P521Avx512fHalfChecked
import NistP.Models.Vartime.P521Avx512fHalfExact
/-! # P-521, AVX-512F design: when the model of `[u]A + [w]B + [t]G` is inconclusive -/
set_option maxRecDepth 100000

namespace NistP.Models.Vartime.P521Avx512f.Model
open NistP.Link NistP.Arith.Net

for_replay half_exact

theorem half_on : halfCheckOn.replay ids half = true := by link_replay

/-- STATUS: P-521, AVX-512F design, variable time: if the table holds the stated multiples of `G`, the function `coreHalf` gives `Z = 0` only if one of
the relations `rels4` holds. -/
theorem coreHalf_exact (tab : ℤ → P521.F × P521.F)
    (ht : ∀ u w : Nat, IsAff ((2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31) : ℤ) • P521.G)
      (tab (2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31))).1
      (tab (2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31))).2)
    {a b c d xa ya xb yb : P521.F} (ha : a.val < 2 ^ 265) (hb : b.val < 2 ^ 265) (hd : d.val < 2 ^ 265) {A B : P521.Point}
    (hA : IsAff A xa ya) (hB : IsAff B xb yb) (hz : (coreHalf tab [a, b, c, d, xa, ya, xb, yb]).getD 2 0 = 0) :
    ∃ r ∈ rels4 a.val b.val (c.val % 2 ^ 265) d.val, named A B r = 0 :=
  half_exact.replay half_on rfl (stages tab ht) (rel_evalNet (stage_width tab) (Bool.and_eq_true_iff.1 half_ok).2) ha hb hd hA hB hz

end NistP.Models.Vartime.P521Avx512f.Model
