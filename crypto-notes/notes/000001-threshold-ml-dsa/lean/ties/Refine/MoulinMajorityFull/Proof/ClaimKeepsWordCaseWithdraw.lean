import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Tie
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordWithdraw
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_withdraw (hR : Reach k M) (d : Drawn) (h : Party G) (c m : Bytes) (f : Fault) (c₀ : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.withdraw c m) f c₀) := by
  refine keeps_word_frame k N fin out last pq r M d h (.withdraw c m) trivial f c₀ ?_
  intro n w t hist u q p ht _ hq hp hpass z s' d' b' asked hst hrun hact
  have hh : ∀ y ∈ hist, y ∈ hist ++ asked := fun y hy => List.mem_append_left _ hy
  have hgood : ∀ y ∈ hist ++ asked, ¬ Bad (Tables.of k r d) y := good_keep ht.good _ _ _ hst
  have hpost := (relay_withdraw k N (Tables.of k r d) t.st t.held h p hp f c m c₀ _ _ hact).2 hpass
  by_cases hc : Formed' c
  · obtain ⟨e1, rfl⟩ := hpost.2 hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    have hw : Words.word (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c₀⟩) (.withdraw c m) =
        .ok (.word true, Words.takeBack (wordIn q ⟨u, f, w.disk h, c₀⟩) (Marked (Tables.of k r d) q (formatted c m))) :=
      if_neg (not_lt.2 hc)
    rw [hw]
    have hA := ht.approvals h q p hq hp
    have hlen : (formatted c m).length < 2 ^ 100 := by
      have h1 := hpass.1.2.1 m (by simp [Public.strings])
      have h2 : c.length ≤ 255 := hc
      simp only [formatted, List.length_append, List.length_cons, List.length_nil]
      omega
    have hsep := sep_of_step hA (fun hcol => hst ⟨rfl, Or.inr (Or.inr hcol)⟩) hpass.1.2.2.2.2.1 hlen
      (withdraw_reads N t.st h p hp f c m c₀ _ _ _ hrun hpass hc)
    refine tied_takeBack ht hh hgood hq hp _ rfl (keyed_marked hA _ hsep) _ (fun m' => ?_) fun L e he => ?_
    · exact or_iff_left fun u => by simp [formatted] at u
    · simp only [Ledger.step, he]; exact if_pos hc
  · obtain ⟨e1, rfl⟩ := hpost.1 hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    have hw : Words.word (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c₀⟩) (.withdraw c m) =
        .ok (.word false, wordIn q ⟨u, f, w.disk h, c₀⟩) := if_pos (not_le.1 hc)
    rw [hw]
    refine tied_still ht hh hgood hq hp _ rfl fun L e he => ?_
    simp only [Ledger.step, he]; exact if_neg hc
end Refine.MoulinMajorityFull
