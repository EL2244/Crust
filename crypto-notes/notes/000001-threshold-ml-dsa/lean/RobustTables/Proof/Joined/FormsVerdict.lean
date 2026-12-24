import RobustTables.Proof.Joined.FormsRounds
import RobustTables.Proof.Joined.FormsAffine
import RobustTools.Proof.Verdict
/-! The name at the end of a joined account. -/
noncomputable section
namespace RobustTables
open Groups

theorem joinedVerdict_of (affine : DeltaAffine) : JoinedVerdict := fun H _ f G S t c π a C T h j p z g ok v s hl fit hC hz hT hg hfit => by
  have sh := (RobustTools.Proof.trueAnswers H f G c π a Set.univ (delta S t c) (h · c) j p (affine G S t c ok s) fit).2 trivial
  have e := ((RobustTools.Proof.verdict H _ π f C _ _ _ z hC sh hz).1 T g hT hg hfit).1
  rw [e]
  exact ⟨fun hp sound => joinedTrue G S t (h j) ok v hl hp sound c, fun no fooled z0 => fooled ⟨v, hl, c, no, z0⟩⟩
theorem joinedVerdict : JoinedVerdict := joinedVerdict_of deltaAffine

end RobustTables
