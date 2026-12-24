import MoulinMajority.WithoutKeyFile.AnyDepth.Proof.Hosts
/-! # The theorems. The values of the bound are in MoulinMajority/AnyDepth. -/
namespace MoulinMajority.WithoutKeyFile.AnyDepth.Main
theorem combined (level : ℕ) : Combined level := AnyDepth.combined level
theorem fixed_at_caps : FixedAtCaps := fixedAtCaps
theorem many_hosts (level : ℕ) : ManyHosts level := manyHosts level
theorem few_hosts : FewHosts := fewHosts
end MoulinMajority.WithoutKeyFile.AnyDepth.Main
