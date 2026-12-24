import ExactSeeds.SlotBatch.Proof.Joined.WrittenMore
/-! # The signer on slots: the claims for the reduction that runs the written draw -/
namespace ExactSeeds.SlotBatch

theorem batchWritten : Batch.Written := Proof.written
theorem nameDraw : Joined.NameDraw := Joined.Proof.nameDraw
theorem sameDraw : Joined.SameDraw := Joined.Proof.sameDraw
theorem writtenUnforgeable : Joined.WrittenUnforgeable := Joined.Proof.writtenUnforgeable
theorem writtenStandard : Joined.WrittenStandard := Joined.Proof.writtenStandard
theorem writtenAtDesign : Joined.WrittenAtDesign := Joined.Proof.writtenAtDesign
theorem writtenDeployed : Joined.WrittenDeployed := Joined.Proof.writtenDeployed
theorem writtenWhole : Joined.WrittenWhole := Joined.Proof.writtenWhole
theorem writtenWholeAtDesign : Joined.WrittenWholeAtDesign := Joined.Proof.writtenWholeAtDesign
theorem writtenKeys : Joined.WrittenKeys := Joined.Proof.writtenKeys_of Joined.Proof.keysReduce
theorem writtenForAll : Joined.WrittenForAll := Joined.Proof.writtenForAll_of writtenUnforgeable
theorem writtenWholeDeployed : Joined.WrittenWholeDeployed := Joined.Proof.writtenWholeDeployed_of writtenWhole
theorem writtenWholeDeployedAtDesign : Joined.WrittenWholeDeployedAtDesign :=
  Joined.Proof.writtenWholeDeployedAtDesign_of writtenWholeAtDesign
end ExactSeeds.SlotBatch
