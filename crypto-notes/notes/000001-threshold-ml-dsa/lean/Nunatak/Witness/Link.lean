import Nunatak.Statement.Protocol
/-! # The link between the two signers -/
namespace Nunatak.Protocol.Witness

/-- A corrupt sender's message is the one that the forger names, whatever was sent, and an honest sender's is the one that it sent. -/
theorem link_carries {α : Type} (named : α) (sent : Option α) : received True named sent = some named ∧ received False named sent = sent := by
  simp [received]
end Nunatak.Protocol.Witness
