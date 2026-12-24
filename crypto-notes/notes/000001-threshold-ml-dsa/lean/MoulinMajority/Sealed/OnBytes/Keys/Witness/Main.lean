import MoulinMajority.Sealed.OnBytes.Keys.Witness.Met
/-! # The witnesses and the controls for the sealed game on bytes with key generation -/
namespace MoulinMajority.Sealed.OnBytes.Keys.Making.Witness
theorem met : Met := Making.met
theorem needsHash : NeedsHash := Making.needsHash
theorem needsKeys : NeedsKeys := Making.needsKeys
end MoulinMajority.Sealed.OnBytes.Keys.Making.Witness
