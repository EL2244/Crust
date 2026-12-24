import Refine.MoulinMajorityFull.Proof.KeyShareMath
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Refine.MoulinMajorityFull.Code
variable {G : Setup} {ρ : ℕ} {S : Finset (Party G)} {l : List ℕ}

def partyPoints (S : Finset (Party G)) : List ℕ := (S.sort (· ≤ ·)).map G.point
def partiesIn (ρ : ℕ) (l : List ℕ) : Finset (Party G) := (G.members ρ).filter (G.point · ∈ l)
def Gapless (G : Setup) : Prop := ∀ j, G.point j ≤ #(G.members (G.committee j))

theorem mem_partyPoints {x : ℕ} : x ∈ partyPoints S ↔ ∃ j ∈ S, G.point j = x := by simp [partyPoints]
theorem partyPoints_length : (partyPoints S).length = #S := by simp [partyPoints]
theorem partyPoints_rises (ok : G.Ok) (h : S ⊆ G.members ρ) : (partyPoints S).Pairwise (· < ·) := by
  rw [partyPoints, List.pairwise_map]
  exact (List.Pairwise.and_mem.1 (sortedLT_sort S).pairwise).imp fun ⟨a, b, c⟩ =>
    (ok.2 ρ).1 (h (by simpa using a)) (h (by simpa using b)) c
theorem partyPoints_rising (ok : G.Ok) (h : S ⊆ G.members ρ) : Rising (partyPoints S) :=
  ⟨by have := (card_le_card h).trans (card_on_le ok ρ); rw [partyPoints_length]; omega, partyPoints_rises ok h, fun x hx => by
    obtain ⟨j, -, rfl⟩ := mem_partyPoints.1 hx
    have := ok.1 j; omega⟩
theorem exists_point (ok : G.Ok) (close : Gapless G) {x : ℕ} (h1 : 1 ≤ x) (hn : x ≤ #(G.members ρ)) : ∃ j ∈ G.members ρ, G.point j = x := by
  have : (G.members ρ).image G.point = Icc 1 #(G.members ρ) := eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    have e : G.committee j = ρ := by simpa [Setup.members] using hj
    exact mem_Icc.2 ⟨(ok.1 j).1, e ▸ close j⟩) (by rw [card_image_of_injOn (ok.2 ρ).1.injOn]; simp)
  exact mem_image.1 (this ▸ mem_Icc.2 ⟨h1, hn⟩)
theorem partyPoints_partiesIn (ok : G.Ok) (close : Gapless G) (h : l.Pairwise (· < ·)) (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ #(G.members ρ)) :
    partyPoints (partiesIn (G := G) ρ l) = l := by
  have r := partyPoints_rises ok (filter_subset (G.point · ∈ l) (G.members ρ))
  refine List.Perm.eq_of_pairwise (fun a b _ _ x y => absurd x (lt_asymm y)) r h
    ((List.perm_ext_iff_of_nodup (r.imp ne_of_lt) (h.imp ne_of_lt)).2 fun x => ?_)
  simp only [mem_partyPoints, partiesIn, mem_filter]
  exact ⟨fun ⟨_, ⟨_, b⟩, e⟩ => e ▸ b, fun m => by
    obtain ⟨j, hj, e⟩ := exists_point ok close (hl x m).1 (hl x m).2
    exact ⟨j, ⟨hj, e ▸ m⟩, e⟩⟩
theorem partyPoints_on (ok : G.Ok) (close : Gapless G) : partyPoints (G.members ρ) = List.range' 1 #(G.members ρ) := by
  rw [← partyPoints_partiesIn (ρ := ρ) ok close List.pairwise_lt_range' fun x hx => by rw [List.mem_range'_1] at hx; omega]
  refine congrArg _ (filter_true_of_mem fun j hj => ?_).symm
  have e : G.committee j = ρ := by simpa [Setup.members] using hj
  have := close j
  have := ok.1 j
  rw [List.mem_range'_1, ← e]; omega

end Refine.MoulinMajorityFull
