import ExactSeeds.SlotBatch.Witness.JoinServes
/-! # All premises on the whole protocol on slots can be met at once -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common

theorem wholeMet_of (h : KeysMet) : WholeMet := by
  intro lever brief again
  obtain ⟨Γ, wide, h⟩ := h lever brief again
  refine ⟨Γ, wide, fun expandA C few => ?_⟩
  obtain ⟨G, S, runs, met⟩ := h expandA C few
  obtain ⟨⟨n, -, -, f, -⟩, -, -, -, approval, -⟩ := wide
  have spare := (runs.fits.engine.packs .two (.top 0 0) ((runs.packs ..).2 ⟨approval, nofun⟩)).1
  refine ⟨G, S, runs, met, setUpServes Γ G S (by omega) (by omega) runs.sized.most met.fits.sets.1
    (fun A => (met.batches A).fits.1.sets.1) ?_ (fun A => ?_) (fun B b => ?_) met.family.1 met.family.2⟩
  · obtain ⟨x, z, e, -⟩ := met.inputs.1 (Classical.arbitrary _)
    exact ⟨x, e.trans_ne nofun⟩
  · obtain ⟨x, y, e, -⟩ := (met.batches A).carries
    exact ⟨x, fun k => by simp [Setup.order, k] at e⟩
  · rw [spare.keys B b, runs.slots.1]
    decide
end ExactSeeds.SlotBatch.Joined.Witness
