import Consensus.Proof.Safety
import Consensus.Proof.Core
/-! Forks among the headers that strict parties enter. -/
namespace Consensus

theorem strict_safety : StrictSafety := fun G n A hL =>
  bound_of_core G n A _ fun log hS hC hA ⟨hprem, x, y, hx, hy, h1, h2⟩ =>
    (core G log hL hS hC hA).1 ⟨x, y, strict_trusted log hprem x hx, strict_trusted log hprem y hy, h1, h2⟩

theorem finality : Finality := fun G n A hL =>
  bound_of_core G n A _ fun log hS hC hA ⟨h, ht, hn⟩ => hn (finality_core G log hL hS hC hA h ht)

end Consensus
