import Refine.Glaze.Crate
import Refine.Glaze.Proof.Hedged.AsCode
import Refine.Glaze.Proof.Hedged.Whole
import Refine.Glaze.Proof.Unread
/-! # The public calls, and the game with hedged seeds: the theorems -/
namespace Refine.Glaze
theorem hedged : Hedges ∧ HedgeParts ∧ PublicCompletes ∧ Unread := ⟨hedges, hedgeParts_hold, publicCompletes, unread⟩
end Refine.Glaze
namespace Refine.Glaze.Play
theorem hedgedAsCode : HostsHedged ∧ HedgedAsCode := ⟨hostsHedged_of, hedgedAsCode_of⟩
theorem seeded : Seeded ∧ Unseeded := ⟨seeded_whole, unseeded_whole⟩
theorem unhedged : Unhedged := unhedged_whole
theorem secureHedged : SecureHedged := secureHedged_whole
theorem closedHedged : ClosedHedged := closedHedged_of Carried.closedCrate
end Refine.Glaze.Play
