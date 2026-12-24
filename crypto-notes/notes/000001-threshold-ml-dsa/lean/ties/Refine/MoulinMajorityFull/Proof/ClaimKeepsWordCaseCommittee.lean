import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordR1Tie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_committee (_hR : Reach k M) (d : Drawn) (ρ : ℕ) (data : Bytes) (hk : k.Ok := by assumption) :
    StepKeeps k N fin out last pq r M d (.committee ρ data) := by
  intro n w t hist u ht _ res hres hst
  obtain ⟨s', d', b', hpath, hres2⟩ := fed_path k N fin out last (Tables.of k r d) (.committee ρ data) u t res hres
  obtain ⟨hp, h1, h2⟩ := relay_committee N t.st ρ data t.held (feedBelow t u) [] _ _ hpath
  have hiff := fits_iff (k := k) ht.committees ht.wire.committees ht.wired.1 ht.wired.2 ρ data (hashOf (Tables.of k r d) data)
  have hgood := good_keep ht.good (.committee ρ data) u res.2.2 hst
  have hc : ¬ Collides (Tables.of k r d) hist res.2.2 := fun e => hst ⟨rfl, Or.inr (Or.inr e)⟩
  by_cases hf : w.Fits k ρ data
  · obtain ⟨e1, e2, e3⟩ := h1 (hiff.2 hf)
    obtain ⟨e4, e5⟩ := Prod.mk.inj e1
    have em : World.move k N (partyQ pq) (Tables.of k r d) u (.committee ρ data) w = (true, w.registered ρ data) := if_pos hf
    have et : res.2.1 = t.registered ρ data (hashOf (Tables.of k r d) data) := by
      rw [hres2, e5, show d' = _ from e2, show b' = _ from e3]; rfl
    rw [em, et]
    exact ⟨e4.symm, tied_registered hk ht hf hc hp hgood⟩
  · obtain ⟨e1, e2, e3⟩ := h2 fun e => hf (hiff.1 e)
    obtain ⟨e4, e5⟩ := Prod.mk.inj e1
    have em : World.move k N (partyQ pq) (Tables.of k r d) u (.committee ρ data) w = (false, w) := if_neg hf
    have et : res.2.1 = t := by rw [hres2, e5, show d' = _ from e2, show b' = _ from e3]; rfl
    rw [em, et]
    exact ⟨e4.symm, ht.succ (fun z hz => List.mem_append_left _ hz) hgood⟩
end Refine.MoulinMajorityFull
