import MoulinHelped.AnyDepth.Proof.Hosts
/-! # The theorems. The values of the bound are in MoulinMajority/AnyDepth. -/
namespace MoulinHelped.AnyDepth.Main
theorem combined (level : ℕ) : Combined level := AnyDepth.combined level
theorem fixed_at_caps : FixedAtCaps := fixedAtCaps
theorem many_hosts (level : ℕ) : ManyHosts level := manyHosts level
theorem few_hosts : FewHosts := fewHosts
theorem own_hosts_met : OwnHostsMet := ownHostsMet
end MoulinHelped.AnyDepth.Main
