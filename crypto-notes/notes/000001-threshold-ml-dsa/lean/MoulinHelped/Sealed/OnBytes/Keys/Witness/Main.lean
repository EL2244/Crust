import MoulinHelped.Sealed.OnBytes.Keys.Witness.Met
/-! # The witnesses and the controls for the sealed game on bytes with key generation -/
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Witness
theorem met : Met := Making.met
theorem needsHash : NeedsHash := Making.needsHash
theorem needsKeys : NeedsKeys := Making.needsKeys
end MoulinHelped.Sealed.OnBytes.Keys.Making.Witness
