import Rime.Correctness.Witness.Sampler
/-! # The sampler at the widths of nonces, rows 15 to 20 -/
namespace Rime.Correctness
set_option maxRecDepth 100000
theorem nonce_1612 : Ready (32 * 161200000, 1) (161200000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1669 : Ready (32 * 166900000, 1) (166900000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1707 : Ready (32 * 170700000, 1) (170700000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1280 : Ready (32 * 128000000, 1) (128000000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1339 : Ready (32 * 133900000, 1) (133900000, 1) (4 * 4) 6 := by decide +kernel
theorem nonce_1072 : Ready (32 * 107200000, 1) (107200000, 1) (4 * 4) 6 := by decide +kernel
end Rime.Correctness
