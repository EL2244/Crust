import Mathlib
/-! # The terms that name no scheme, at 25 parties -/
set_option exponentiation.threshold 600
namespace Seed.Session.Whole

theorem squares {q c : ℝ} (hq : 2 ^ 64 ≤ q) (h0 : 0 ≤ c) (hc : c ≤ 2 ^ 40) :
    (27 * (6 * q) + 9 * 26 ^ 2 * c + 2) ^ 2 / 2 ^ 384 + (26 * (3 * q)) ^ 2 / 2 ^ 384 ≤ q ^ 2 / 2 ^ 369 := by
  have a : 27 * (6 * q) + 9 * 26 ^ 2 * c + 2 ≤ 162.001 * q := by nlinarith
  have b : (27 * (6 * q) + 9 * 26 ^ 2 * c + 2) ^ 2 ≤ (162.001 * q) ^ 2 := by gcongr
  have d : (27 * (6 * q) + 9 * 26 ^ 2 * c + 2) ^ 2 + (26 * (3 * q)) ^ 2 ≤ 2 ^ 15 * q ^ 2 := by nlinarith [sq_nonneg q]
  calc _ = ((27 * (6 * q) + 9 * 26 ^ 2 * c + 2) ^ 2 + (26 * (3 * q)) ^ 2) / 2 ^ 384 := (add_div ..).symm
    _ ≤ 2 ^ 15 * q ^ 2 / 2 ^ 384 := by gcongr
    _ = _ := by ring

theorem lines {q c L n r a v : ℝ} (hq : 2 ^ 64 ≤ q) (h0 : 0 ≤ c) (hc : c ≤ 2 ^ 40) (hL : L ≤ 1250 * 2 ^ 20)
    (n0 : 0 ≤ n) (hn : n ≤ 26 * 2 ^ 20) (hr : r ≤ 25 * 2 ^ 20) (a0 : 0 ≤ a) (ha : a ≤ 2 ^ 20) (v0 : 0 ≤ v)
    (hv : v ≤ 2 ^ 15) :
    L * (n / 2 ^ 512 + 2 * (6 * q + 27 ^ 2 * c) / 2 ^ 256 + 2 * (6 * q + 27 ^ 2 * c) / 2 ^ 256) +
      a * (2 * (6 * q + 27 ^ 2 * c) / 2 ^ 256) + 2 * (6 * q) * (1 / 2 ^ 249) +
      ((q + r) * 1 / 2 ^ 256 + (q + a) * a / 2 ^ 512) +
      ((q + r * v * 25 ^ 2) * (1 / 3329 ^ 21) + (q + r * 25) * 3268760 * (1 / 3329 ^ 36) + q / 2 ^ 256) ≤
        q / 2 ^ 221 := by
  have t : 6 * q + 27 ^ 2 * c ≤ 6.0001 * q := by nlinarith
  have rv : r * v ≤ 25 * 2 ^ 20 * 2 ^ 15 := by gcongr
  have q0 : 0 ≤ q := le_trans (by positivity) hq
  calc _ ≤ 1250 * 2 ^ 20 * (q / 2 ^ 512 + 2 * (6.0001 * q) / 2 ^ 256 + 2 * (6.0001 * q) / 2 ^ 256) +
      2 ^ 20 * (2 * (6.0001 * q) / 2 ^ 256) + 2 * (6 * q) * (1 / 2 ^ 249) +
      ((q + q) * 1 / 2 ^ 256 + (q + q) * 2 ^ 20 / 2 ^ 512) +
      ((q + q) * (1 / 2 ^ 245) + (q + q) * 3268760 * (1 / 2 ^ 400) + q / 2 ^ 256) := by
        gcongr <;> nlinarith
    _ = q * (1250 * 2 ^ 20 * (1 / 2 ^ 512 + 2 * 6.0001 / 2 ^ 256 + 2 * 6.0001 / 2 ^ 256) +
      2 ^ 20 * (2 * 6.0001 / 2 ^ 256) + 12 * (1 / 2 ^ 249) + (2 / 2 ^ 256 + 2 * 2 ^ 20 / 2 ^ 512) +
      (2 * (1 / 2 ^ 245) + 2 * 3268760 * (1 / 2 ^ 400) + 1 / 2 ^ 256)) := by ring
    _ ≤ q * (1 / 2 ^ 221) := by gcongr; norm_num
    _ = _ := by ring
end Seed.Session.Whole
