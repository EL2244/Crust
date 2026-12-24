import Rime.Estimates.Repair.Proof.Closed.All
import Rime.Estimates.Repair.Proof.Forgery.All
import Rime.Estimates.Repair.Statement.ForgeryClosed
namespace Rime.Estimates.Repair.Model
open Finset
theorem closedForm_of (H : ∀ [Caps], Closed.Claim) : ClosedForm := by
  intro ρ hρ W C' ld k f cap u c q N w A ε hw hq hN e
  let _ := k.caps
  refine ⟨fun a cov => ?_, fun a cov => ?_⟩
  · obtain ⟨l, m⟩ := least ρ hρ W w A hw
    refine (l k c).trans (sum_le_sum fun h hh => ?_)
    have s := pass_both relayed (moved h A)
    exact (below_both (W := counting W h) ties u c (m h).1 _).trans (H ρ hρ (counting W h) C' ld (fit_counting f (mem_sdiff.1 hh).2) cap c q _ _ _ ε _
      (m h).1 (s.2.2 q ((m h).2.2.2 q hq)) (s.2.1 N ((m h).2.2.1 N hN)) e (cov h (mem_sdiff.1 hh).2))
  · have s := pass_both relayed A
    exact (below_both ties u c hw _).trans (H ρ hρ W C' ld f cap c q _ _ _ ε _ hw (s.2.2 q hq) (s.2.1 N hN) e cov)
/-- The classical bound in closed form for the forgery game. -/
theorem closedForm : ClosedForm := closedForm_of Closed.claims.1
end Rime.Estimates.Repair.Model
