import MoulinMajority.Counted.Kept.Proof.All
import MoulinMajority.Counted.Kept.Proof.CombinedAll
import MoulinMajority.Counted.Kept.Quantum
import MoulinMajority.Counted.Kept.Controls
import MoulinMajority.Counted.Sizes
import MoulinMajority.Counted.Proof.KeyOnly.All
import MoulinMajority.Counted.Proof.Combined.All
import MoulinMajority.Counted.Proof.Forgery.All
import MoulinMajority.Counted.Witness.Proof.ForgeryAll
import MoulinMajority.Counted.Witness.Proof.ForgeryCost
import MoulinMajority.Proof.AllKeys.All
import MoulinMajority.Counted.Witness.Proof.CombinedAll
import MoulinMajority.Counted.Witness.Proof.CombinedCost
/-! # Top theorems with counted reductions -/
namespace MoulinMajority
theorem OnBytes.combined_counted : Counted.Combined.Numbers.Claims := Counted.Combined.Numbers.claims
theorem OnBytes.combined_counted_met : Counted.Combined.Witness.Claims := Counted.Combined.Witness.claims
theorem ManyKeys.forgery_counted : Counted.Forgery.Numbers.Claims := Counted.Forgery.Numbers.claims
theorem ManyKeys.forgery_counted_met : Counted.Forgery.Witness.Claims := Counted.Forgery.Witness.claims
theorem key_only_counted : Counted.KeyOnly.Claims := Counted.KeyOnly.claims
theorem key_only_counted_met : Counted.KeyOnly.Met := Counted.KeyOnly.met
theorem ManyKeys.forgery_kept : Counted.Kept.Numbers.Claims := Counted.Kept.Numbers.claims
theorem OnBytes.combined_kept : Counted.Kept.Combined.Numbers.Claims := Counted.Kept.Combined.Numbers.claims
theorem counted_sizes : Counted.Sizes := Counted.sizes
/-! The claims on all keys at once are not counted. -/
theorem all_keys : AllKeys.Claims := AllKeys.security.1
theorem all_keys_met : AllKeys.Witness.Witnesses := AllKeys.security.2
end MoulinMajority
