import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Tie
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordWithdraw
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_withdrawVouches (hR : Reach k M) (d : Drawn) (h : Party G) (f : Fault) (c₀ : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h .withdrawVouches f c₀) := by
  refine keeps_word_frame k N fin out last pq r M d h .withdrawVouches trivial f c₀ ?_
  intro n w t hist u q p ht _ hq hp hpass z s' d' b' asked hst _ hact
  have hh : ∀ y ∈ hist, y ∈ hist ++ asked := fun y hy => List.mem_append_left _ hy
  have hgood : ∀ y ∈ hist ++ asked, ¬ Bad (Tables.of k r d) y := good_keep ht.good _ _ _ hst
  obtain ⟨e1, rfl⟩ := (relay_withdrawVouches k N (Tables.of k r d) t.st t.held h p hp f c₀ _ _ hact).2 hpass
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  have hw : Words.word (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c₀⟩) .withdrawVouches =
      .ok (.word true, Words.takeBack (wordIn q ⟨u, f, w.disk h, c₀⟩) (Vouched (Tables.of k r d) q)) := rfl
  rw [hw]
  have hA := ht.approvals h q p hq hp
  refine tied_takeBack ht hh hgood hq hp _ rfl (keyed_vouched hA) _ (fun m' => ?_) fun L e he => ?_
  · exact ⟨fun u => u.elim (fun e => by rw [e]; rfl) (·.2), fun u => Or.inr ⟨rfl, u⟩⟩
  · simp only [Ledger.step, he]
end Refine.MoulinMajorityFull
