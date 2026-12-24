import MoulinMajority.AnyDepth.Proof.Hosts
import MoulinMajority.AnyDepth.Proof.Values
/-! # The theorems -/
namespace MoulinMajority.AnyDepth.Main
theorem combined (level : ℕ) : Combined level := AnyDepth.combined level
theorem fixed_at_caps : FixedAtCaps := fixedAtCaps
theorem split : Split := AnyDepth.split
theorem quantum_values : QuantumValues := quantumValues
theorem beside_search : BesideSearch := besideSearch
theorem classical_values : ClassicalValues := classicalValues
theorem void_range : VoidRange := voidRange
theorem many_hosts (level : ℕ) : ManyHosts level := manyHosts level
theorem few_hosts : FewHosts := fewHosts
theorem own_hosts_met : OwnHostsMet := ownHostsMet
end MoulinMajority.AnyDepth.Main
