import Refine.MoulinMajorityFull.Proof.GreetCaps
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem madeBelow_lt (t : MoulinMajority.Task G) (p i q : ℕ) (hq : q ∈ madeBelow t p i) : q < i := by
  simp only [madeBelow, List.mem_filter, List.mem_range] at hq
  exact hq.1

end Refine.MoulinMajorityFull
