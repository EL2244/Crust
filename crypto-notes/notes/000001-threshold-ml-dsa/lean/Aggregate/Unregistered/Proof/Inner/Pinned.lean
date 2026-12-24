import Aggregate.Unregistered.Proof.Inner.All
import Aggregate.Unregistered.Proof.Inner.PinAll

namespace Aggregate.Iop.Inner.Any

theorem pinned_sound : PinnedStmt := fun c hc ids₁ l f₁ hl hi hg =>
  have h := pinned_tables.2.2 c hc ids₁ l hl hi
  base_sound _ f₁ h.1 h.2.1 hg

theorem pinned_live : PinnedLiveStmt := fun c hc ids₁ l a f₁ hl hi =>
  have h := pinned_tables.2.2 c hc ids₁ l hl hi
  base_live _ a f₁ h.1 h.2.2

theorem pinned_all : PinnedTablesStmt ∧ PinnedStmt ∧ PinnedLiveStmt := ⟨pinned_tables, pinned_sound, pinned_live⟩

end Aggregate.Iop.Inner.Any
