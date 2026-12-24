import MoulinMajority.Proof.Selection.SureNote
import MoulinMajority.Proof.Selection.SurePick
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup}

theorem Selector.Inv.failed {ρ : ℕ} {L : Finset (Party G)} {p : Selector G} (h : p.Inv ρ L) (b : Bool) :
    ({ p with failed := b } : Selector G).Inv ρ L := ⟨h.named, h.nodup, h.pairs, h.pairsNodup, h.matched, h.apart⟩

theorem found_empty_true {ρ : ℕ} {L K : Finset (Party G)} {S : List (Party G)} : Finding.Sound ρ L K S ({} : Finding G) := by
  refine ⟨by simp, by simp, ⟨List.nodup_nil, by simp⟩, by simp⟩

theorem life_inv {ρ : ℕ} {L : Finset (Party G)} (hG : G.Ok) (hL : #(L ∩ G.members ρ) ≤ G.f ρ) {n : ℕ} {p : Selector G}
    (h : History ρ L univ n p) : p.Inv ρ L := by
  induction h with
  | start => exact ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩
  | picks z _ ih => exact (pickInv _ _ _ _ z ih).1
  | signs _ ih => exact ih.failed false
  | chance z _ hS ih =>
    have hp := pickInv _ _ _ _ z ih
    exact noteInv _ _ _ univ _ _ _ hG hL hp.1 (hp.2.1 _ (Option.mem_def.mpr hS)) found_empty_true
  | fails z b _ hW hWS hSA hy ih =>
    have hp := pickInv _ _ _ _ z ih
    exact noteInvOn hG hL (hp.1.failed b) ((drawn_on hW hWS hSA).picked ih) hWS hy.on.1

theorem sure : SelectionSound := by
  intro G ρ L n p hG hL h
  have hi := life_inv hG hL h
  exact ⟨fun i hi' => (hi.named i hi').1, fun e he => (hi.pairs e he).2.2⟩
end MoulinMajority
