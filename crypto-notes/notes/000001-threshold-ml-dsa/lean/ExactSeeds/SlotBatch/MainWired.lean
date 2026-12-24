import ExactSeeds.SlotBatch.Witness.OnWritten
/-! # The signer on slots: the claims on written circuits -/
namespace ExactSeeds.SlotBatch

theorem wired : Prep.Design.Written := Prep.Wired.written
theorem writtenMet : Joined.WrittenMet := Witness.Written.writtenMet
theorem signsWritten : Joined.SignsWritten := Witness.Written.signsWritten
end ExactSeeds.SlotBatch
