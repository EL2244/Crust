import MoulinHelped.Counted.Kept.Proof.All
import MoulinHelped.Counted.Kept.Proof.CombinedAll
import MoulinHelped.Counted.Kept.Quantum
import MoulinHelped.Counted.Kept.Controls
import MoulinHelped.Counted.Sizes
import MoulinHelped.Counted.Proof.KeyOnly.All
import MoulinHelped.Counted.Proof.Combined.All
import MoulinHelped.Counted.Proof.Forgery.All
import MoulinHelped.Counted.Witness.Proof.ForgeryAll
import MoulinHelped.Counted.Witness.Proof.ForgeryCost
import MoulinHelped.Counted.Witness.Proof.CombinedAll
import MoulinHelped.Counted.Witness.Proof.CombinedCost
/-! # Top theorems with counted reductions -/
namespace MoulinHelped
theorem OnBytes.combined_counted : Counted.Combined.Numbers.Claims := Counted.Combined.Numbers.claims
theorem OnBytes.combined_counted_met : Counted.Combined.Witness.Claims := Counted.Combined.Witness.claims
theorem ManyKeys.forgery_counted : Counted.Forgery.Numbers.Claims := Counted.Forgery.Numbers.claims
theorem ManyKeys.forgery_counted_met : Counted.Forgery.Witness.Claims := Counted.Forgery.Witness.claims
theorem key_only_counted : Counted.KeyOnly.Claims := Counted.KeyOnly.claims
theorem key_only_counted_met : Counted.KeyOnly.Met := Counted.KeyOnly.met
theorem ManyKeys.forgery_kept : Counted.Kept.Numbers.Claims := Counted.Kept.Numbers.claims
theorem OnBytes.combined_kept : Counted.Kept.Combined.Numbers.Claims := Counted.Kept.Combined.Numbers.claims
theorem counted_sizes : Counted.Sizes := Counted.sizes
end MoulinHelped
