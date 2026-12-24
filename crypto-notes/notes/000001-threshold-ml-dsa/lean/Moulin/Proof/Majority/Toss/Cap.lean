import Common.Laws
import Moulin.Engine.Program
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace Moulin.Engine.Maj.Toss
namespace Cap
open Classical Finset
variable {G : Setup} {t : Task G}

theorem honest_of_card (hG : G.Ok) {r : ℕ} {S : Finset (Party G)} (hS : S ⊆ G.on r) (h : G.t r ≤ #S) : (S \ G.C).Nonempty := by
  rw [sdiff_nonempty]; intro hC
  have := card_le_card (subset_inter hS hC); have := (hG.2 r).2.2.2.1; omega
theorem old_honest (hG : G.Ok) (ht : t.Ok) : (t.old \ G.C).Nonempty := by
  obtain ⟨k⟩ := t
  cases k with
  | make r => exact honest_of_card hG Subset.rfl (ht.1 r rfl)
  | batch => exact honest_of_card hG ht.2.1 ht.2.2.1
  | hand => exact honest_of_card hG ht.2.1 ht.2.2.1

end Cap

end Moulin.Engine.Maj.Toss
