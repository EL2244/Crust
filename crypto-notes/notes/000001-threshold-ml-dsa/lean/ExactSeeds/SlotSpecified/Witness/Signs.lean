import ExactSeeds.SlotSpecified.Witness.SignsWide
import ExactSeeds.SlotSpecified.Witness.SignsTyped
import ExactSeeds.SlotSpecified.Witness.SignsSessionTop
import ExactSeeds.SlotSpecified.Witness.SignsCell
import ExactSeeds.SlotSpecified.Witness.SignsMakes
import ExactSeeds.SlotSpecified.Witness.SignsSplits
/-! # A key, a batch and a signature in the game on the engine as specified -/
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness

/-- **A key is stored, and either it is odd or a signature comes out under it.** -/
theorem signs : Signs := Signing.signs_of Signing.toTyped Signing.asSession Signing.toCell Signing.makes Signing.splits
open ExactSeeds.Joined.Witness.Signing (light light_ball calm_of) in
/-- **A signature comes out** where no key is odd. -/
theorem issues : Issues := by
  obtain ⟨A, r⟩ := SlotBatch.Witness.Join.exists_regular
  refine ⟨A, light, r, fun z => by simpa [light_ball] using congrFun z 0, fun lever brief again => ?_⟩
  obtain ⟨Γ, wide, all⟩ := signs lever brief again
  obtain ⟨G, S, Z, z, β, P, met, signed⟩ := all fun _ => A
  refine ⟨Γ, wide, G, S, Z, z, β, P, met, fun h₁ h₂ h₃ => (signed h₁ h₂ h₃).imp fun T k => k.imp fun v k H short msg => ?_⟩
  have never (kid : S.Kid) : ¬ Suite.Odd H kid msg := by
    rintro (n | ⟨mu, -, c⟩)
    · exact n (by rw [wide.1.2.2.2.1, show kid.pk.1.2 = A from congrFun met.fits.1.keys.1.matrix _]; exact r)
    · rw [calm_of short] at c; norm_num at c
  have e : Suite.Answered (S := S) H ∅ msg = fun a m st => a.2.1 = msg ∧ Suite.Issued H ∅ a m st := by
    funext a m st
    simp only [Suite.Answered, never a.1, and_false, or_false]
  exact ⟨never, e ▸ k H msg⟩
end ExactSeeds.SlotBatch.Joined.Specified.Witness
