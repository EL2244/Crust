import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Top
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.More
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Whole
/-! # The theorems on the sealed game on bytes, with parties that fall during the game -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes
theorem to_process : ToProcess := toProcess
theorem relay_counts : Relays := relays
theorem bytes_unforgeable : BytesUnforgeable := unforgeable_of toProcess relays Whole.unforgeable
theorem bytes_unforgeable_by : BytesUnforgeableBy := unforgeableBy_of toProcess relays Whole.unforgeable_under
theorem bytes_unforgeable_quantum : BytesUnforgeableQuantum := quantum_of bytes_unforgeable_by
theorem bytes_secret : BytesSecret := secret_of toProcess relays Whole.secret
theorem bytes_secret_by : BytesSecretBy := secretBy_of toProcess relays Whole.secret_under
theorem bytes_secret_quantum : BytesSecretQuantum := secretQuantum_of bytes_secret_by
theorem bytes_each_level : BytesLevels := bytesLevels
theorem bytes_forks_borne : BytesBorne := bytesBorne
theorem bytes_oracles_passed : BytesOraclesPassed := bytesOraclesPassed
theorem process_unforgeable : Unforgeable := Whole.unforgeable
theorem process_unforgeable_quantum : UnforgeableQuantum := Whole.unforgeable_quantum
theorem process_unforgeable_under : UnforgeableUnder := Whole.unforgeable_under
theorem process_secret : Secret := Whole.secret
theorem process_secret_quantum : SecretQuantum := Whole.secret_quantum
theorem process_secret_under : SecretUnder := Whole.secret_under
theorem process_each_level : Levels := Whole.each_level
theorem process_forks_borne : Borne := Whole.few_forks_borne
theorem process_oracles_passed : OraclesPassed := Whole.oracles_passed
theorem reduction_counted : Counted := Whole.counted
theorem light_solvers : Light := Whole.light_solvers
end MoulinMajority.Adaptive.Sealed.OnBytes
