import Rime.Estimates.Witness.Live.Samp
namespace Rime.Estimates.Live
set_option maxRecDepth 100000
theorem nonce_0 : Zeroes (32 * 225500000, 1) (225500000, 1) := by decide +kernel
theorem nonce_1 : Zeroes (32 * 228200000, 1) (228200000, 1) := by decide +kernel
end Rime.Estimates.Live
