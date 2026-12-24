import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Top
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Main
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.OwnKey.Main
/-! # The theorems on the sealed game on bytes with key generation -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
theorem to_process : ToProcess := toProcess
theorem relay_counts : Relays := relays
theorem unforgeable : Unforgeable := unforgeable_of toProcess relays RealKem.Main.unforgeable
theorem unforgeable_by : UnforgeableBy := unforgeableBy_of toProcess relays RealKem.Main.unforgeable_under
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of unforgeable_by
theorem unforgeable_here : UnforgeableHere := here_of toProcess relays RealKem.OwnKey.unforgeable
theorem unforgeable_here_by : UnforgeableHereBy := hereBy_of toProcess relays RealKem.OwnKey.unforgeable_under
theorem unforgeable_here_quantum : UnforgeableHereQuantum := hereQuantum_of unforgeable_here_by
theorem secret : Secret := secret_of toProcess relays RealKem.Main.secret
theorem secret_by : SecretBy := secretBy_of toProcess relays RealKem.Main.secret_under
theorem secret_quantum : SecretQuantum := secretQuantum_of secret_by
theorem reduction_counted : RealKem.Counted := RealKem.Main.counted
theorem solvers_counted : RealKem.SolverCounted := RealKem.Main.solver_counted
theorem own_key_is_stricter : RealKem.Stricter := RealKem.OwnKey.stricter
theorem short_test : RealKem.ShortTest := RealKem.OwnKey.short_test
theorem one_call_for_a_call : RealKem.Pointwise := RealKem.Main.pointwise
end MoulinMajority.Sealed.OnBytes.Chosen.Making
