import Rime.Estimates.Witness.Live.Samp
namespace Rime.Estimates.Live
set_option maxRecDepth 100000
theorem nonce_2 : Zeroes (32 * 230900000, 1) (230900000, 1) := by decide +kernel
theorem nonce_3 : Zeroes (32 * 166900000, 1) (166900000, 1) := by decide +kernel
end Rime.Estimates.Live
