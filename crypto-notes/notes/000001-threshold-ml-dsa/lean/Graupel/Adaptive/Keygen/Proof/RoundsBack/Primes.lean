import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.Ratio
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.Spreads
/-! # Exact draws in the later rounds cost a factor near 1 -/
namespace Graupel.Adaptive.Keygen.RoundsBack
theorem primes : Primes := Prime.primes_of Prime.spreads
end Graupel.Adaptive.Keygen.RoundsBack
