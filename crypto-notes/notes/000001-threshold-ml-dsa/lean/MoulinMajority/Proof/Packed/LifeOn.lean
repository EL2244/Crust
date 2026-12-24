import MoulinMajority.Model.Selection
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup}

theorem Finding.Fair.on {ρ : ℕ} {L K : Finset (Party G)} {W S : List (Party G)} {y : Finding G} (h : y.Fair ρ L K S)
    (hm : y.misfit.isSome → S = W) : y.FairOn ρ L K W S := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by simp⟩, ⟨by simp, by simp, ⟨List.nodup_nil, by simp⟩, fun x hx => ?_⟩, h.2⟩
  have hx' : y.misfit = some x := hx
  rw [← hm (by simp [hx'])]
  exact h.1.2.2.2 x hx'
end MoulinMajority
