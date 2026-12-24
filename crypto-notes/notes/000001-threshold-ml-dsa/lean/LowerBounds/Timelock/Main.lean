import LowerBounds.Timelock.Proof.Kem.Claims
import LowerBounds.Timelock.Proof.Far.Claims
/-! # Timelocks without identity-based encryption: the theorems -/
namespace LowerBounds.Timelock

/-- Short advice gives few valid public keys that the program did not make itself. -/
theorem sparse_keys : ClaimSparse := sparse_holds
/-- For schemes that encapsulate and then wrap, `b` public bits serve about `(b + λ)/(len - κ - λ/2 - 1)` views at most. -/
theorem kem_horizon : ClaimHorizon := horizon_holds
/-- Security against all programs with a stated number of calls gives the two premises. -/
theorem kem_horizon_calls : ClaimCalls := calls_holds
/-- For an ideal KEM at the sizes of ML-KEM-768, a view that loses at most 1% costs 8,768 or 5,237 public bits, less 266 or 262 over all views. -/
theorem kem_horizon_bits : ClaimBits := bits_holds
/-- Serving every delay within a factor `1 + ε` needs about `1/ε` far keys for each doubling. -/
theorem far_keys : Far.ClaimLower := Far.lower_holds
/-- For `ε ≤ 1`, in the limit of long horizons each doubling costs nearly `1/ε + 1/2` far keys. -/
theorem far_keys_slope : Far.ClaimSlope := Far.slope_holds
/-- The binary schedule serves every delay with `1/ε + 1/2` far keys for each doubling. -/
theorem binary_schedule : Far.ClaimBinary := Far.binary_holds
/-- Two rows of numbers: at least 28.7 and 176.7 far keys, and the binary schedule at most 34.41 and 200.95. -/
theorem far_keys_row : Far.ClaimRow := Far.row_holds

end LowerBounds.Timelock
