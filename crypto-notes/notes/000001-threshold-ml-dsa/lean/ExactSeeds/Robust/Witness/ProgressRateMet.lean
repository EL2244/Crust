import ExactSeeds.Robust.Witness.ProgressRate
import ExactSeeds.Robust.Witness.ProgressTrue
import ExactSeeds.Robust.Witness.IdealProfiles
/-! # The robust form on points: the rate of signing on written jobs -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine
open Further (Regular)

/-- Witness: among `3f + 1` holders with `f ≤ 12` and nobody faulty, take the design's slots and sizes, the rule that strikes each blamed party, and
jobs on one message. There are an engine and a matrix such that, for every fixed hash, rule of the batches, message and key with `s₁ = 0` and
`s₂` in `[-4, 4]`, each of up to `2^64` attempts signs with chance at least 0.176. No premise on jobs or programs is left. The figure follows from
the claims, and no run is played by hand. -/
theorem rate_met (f : ℕ) (few : f ≤ 12) : ∃ (G : Engine (holders f)) (M : Mat), G.Sized ∧ G.Fits ∧ G.corrupt = ∅ ∧
    ∀ (H E) (ρ : Rule) (z : ρ.Z) (rho : Rho) (msg : Bytes) (s₂ : Vec 6 ℤ) known key (runs i : ℕ), size s₂ ≤ 4 → runs ≤ 2 ^ 64 → i < runs →
      0.176 ≤ (((World.plain H E).env.law (G.onPoints ρ _ runs (rho, M) (0, s₂) (beside H E (silent G ρ)
        (chair H E ((rho, M), image M (0, s₂)) known key (striking z msg) runs)))).toOuterMeasure
          {y | SignsAt H (rho, M) (0, s₂) (striking z msg) i y}).toReal := by
  have V : (holders f).Valid := holders_valid (by omega)
  obtain ⟨G, sized, fits, nobody, ⟨M, r⟩, all⟩ := rate_at_design (holders f) V rfl few
  exact ⟨G, M, sized, fits, nobody, fun H E ρ z rho msg s₂ known key runs i short many lt =>
    all H E ρ (rho, M) s₂ known key (striking z msg) runs (silent G ρ) 0 i r short many lt (Nat.zero_le _) (fun _ _ => trivial)
      fun l => ⟨strike_large V l, trivial, fun _ _ => ⟨le_rfl, by positivity⟩⟩⟩
end ExactSeeds.Robust.Witness
