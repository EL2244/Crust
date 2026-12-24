import Rime.Correctness.Witness.Sampler
/-! # The sampler at the widths of nonces, rows 8 to 14 -/
namespace Rime.Correctness
set_option maxRecDepth 100000
theorem nonce_1206 : Ready (32 * 120600000, 1) (120600000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1273 : Ready (32 * 127300000, 1) (127300000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1012 : Ready (32 * 101200000, 1) (101200000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_2228 : Ready (32 * 222800000, 1) (222800000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_2255 : Ready (32 * 225500000, 1) (225500000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_2282 : Ready (32 * 228200000, 1) (228200000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_2309 : Ready (32 * 230900000, 1) (230900000, 1) (4 * 4) 6 := by decide +kernel
end Rime.Correctness
