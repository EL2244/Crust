import RobustTools.Proof.Grids.Rounds
import RobustTools.Proof.Grids.Affine
import RobustTools.Proof.Verdict
/-! The name at the end of an account on grids. -/
noncomputable section
namespace RobustTools
open Grids

theorem Grids.gridVerdict_of (affine : DeltaAffine) : GridVerdict := fun H _ f G S t c π a C T h j p z g ok v s hl fit hC hz hT hg hfit => by
  have sh := (RobustTools.Proof.trueAnswers H f G c π a Set.univ (delta S t c) (h · c) j p (affine G S t c ok s) fit).2 trivial
  have e := ((RobustTools.Proof.verdict H _ π f C _ _ _ z hC sh hz).1 T g hT hg hfit).1
  rw [e]
  exact ⟨fun hp sound => gridTrue G S t (h j) ok v hl hp sound c, fun no fooled z0 => fooled ⟨v, hl, c, no, z0⟩⟩
theorem Grids.gridVerdict : GridVerdict := gridVerdict_of deltaAffine

end RobustTools
