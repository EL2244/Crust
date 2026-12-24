import Common.Channels.Quantum.Main
import Common.Channels.Quantum.Proof.SameCalls
import Common.Channels.Quantum.Witness.Probe
/-! # The theorems on the real game, the solvers and forgeries, against quantum adversaries -/
namespace Common.Channels.Quantum.Solvers.Main

theorem played : Played := Quantum.played
theorem solvers : Solvers := Quantum.solvers
theorem covers : Covers := Quantum.covers
theorem forgeries : Forgeries := forgeries_of Quantum.Main.realizes
theorem probes : ∀ a e e', Witness.Probes a e e' := Witness.probes
theorem binds : Witness.Binds := Witness.binds
theorem misreads : ∀ a, Witness.Misreads a := Witness.misreads
theorem same_calls : SameCalls := sameCalls_holds
end Common.Channels.Quantum.Solvers.Main
