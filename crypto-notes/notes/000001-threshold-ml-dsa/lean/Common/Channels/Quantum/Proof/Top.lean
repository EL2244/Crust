import Common.Channels.Quantum.Proof.Assemble
import Common.Channels.Quantum.Proof.SimMain
/-! # Both ends of the chain -/
namespace Common.Channels.Quantum

theorem ends : Ends := ends_of_sims (fun _ _ _ _ => simA1) (fun _ _ _ _ => simHF) (fun _ _ _ _ => simFD) fun _ _ _ _ => capped
end Common.Channels.Quantum
