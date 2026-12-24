import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Tie
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordWithdraw
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_unvouch (hR : Reach k M) (d : Drawn) (h : Party G) (rb : Bytes) (f : Fault) (c₀ : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.withdrawVouch rb) f c₀) := by
  refine keeps_word_frame k N fin out last pq r M d h (.withdrawVouch rb) trivial f c₀ ?_
  intro n w t hist u q p ht _ hq hp hpass z s' d' b' asked hst hrun hact
  have hh : ∀ y ∈ hist, y ∈ hist ++ asked := fun y hy => List.mem_append_left _ hy
  have hgood : ∀ y ∈ hist ++ asked, ¬ Bad (Tables.of k r d) y := good_keep ht.good _ _ _ hst
  obtain ⟨e1, rfl⟩ := (relay_unvouch k N (Tables.of k r d) t.st t.held h p hp f rb c₀ _ _ hact).2 hpass
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  have hw : Words.word (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c₀⟩) (.withdrawVouch rb) =
      .ok (.word true, Words.takeBack (wordIn q ⟨u, f, w.disk h, c₀⟩)
        (Marked (Tables.of k r d) q ((Tables.of k r d).holding rb))) := rfl
  rw [hw]
  have hA := ht.approvals h q p hq hp
  have hl : ((Tables.of k r d).holding rb).length = 65 := by simp [Tables.holding, Tables.hashed]
  have hsep := sep_of_step hA (fun hcol => hst ⟨rfl, Or.inr (Or.inr hcol)⟩) hpass.1.2.2.2.2.1 (by rw [hl]; norm_num)
    (unvouch_reads N t.st h p hp f rb c₀ _ _ _ hrun hpass)
  refine tied_takeBack ht hh hgood hq hp _ rfl (keyed_marked hA _ hsep) _ (fun m' => ?_) fun L e he => ?_
  · exact or_iff_left fun u => absurd (hl.symm.trans (congrArg List.length u.1)) (by decide)
  · simp only [Ledger.step, he]
end Refine.MoulinMajorityFull
