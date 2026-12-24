import RimeCapped.Proof.Any.End.Flips
import RimeCapped.Proof.Any.End.Top
/-! # Any T of N: from Game 9′ of proofs/rime-capped-any.md, with a uniform image, to SelfTargetMSIS -/
namespace RimeCapped.Any
theorem endStep_of_slots (h : Slots) : EndStep := endStep_of flips h
end RimeCapped.Any
