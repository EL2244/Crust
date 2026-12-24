import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Met
/-! # The witnesses and the controls for the sealed game on bytes with chosen keys -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Witness
theorem met : Met := Making.met
theorem needsKeys : NeedsKeys := Making.needsKeys
theorem needsCohort : NeedsCohort := Making.needsCohort
theorem needsHash : NeedsHash := Making.needsHash
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Witness
