import Rime.Correctness.Witness.Sampler
/-! # The sampler at the widths of nonces, rows 1 to 7 -/
namespace Rime.Correctness
set_option maxRecDepth 100000
theorem nonce_2100 : Ready (32 * 210000000, 1) (210000000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_2134 : Ready (32 * 213400000, 1) (213400000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_2161 : Ready (32 * 216100000, 1) (216100000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_2184 : Ready (32 * 218400000, 1) (218400000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1514 : Ready (32 * 151400000, 1) (151400000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1567 : Ready (32 * 156700000, 1) (156700000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1618 : Ready (32 * 161800000, 1) (161800000, 1) (4 * 4) 6 := by decide +kernel
end Rime.Correctness
