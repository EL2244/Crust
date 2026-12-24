import RobustTools.Proof.Verdict
import RobustTools.Proof.FormsRounds
import RobustTools.Proof.FormsAffine
/-! The name at the end of an account. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common

theorem ownValue : OwnValue := fun _ _ _ G S t c π a h j p ok v hl hp sound => by
  rw [trueAccount G S t h ok v hl hp sound c, veil_self, add_zero]

theorem accountVerdict : AccountVerdict := fun H _ f G S t c π a C T h j p z g ok v s hl fit hC hz hT hg hfit => by
  have sh := (trueAnswers H f G c π a Set.univ (Checks.delta S t c) (h · c) j p (deltaForm G S S t t c ok s).1 fit).2 trivial
  have e := ((verdict H _ π f C _ _ _ z hC sh hz).1 T g hT hg hfit).1
  rw [e]
  exact ⟨fun hp sound => trueAccount G S t (h j) ok v hl hp sound c, fun no fooled z0 => fooled ⟨v, hl, c, no, z0⟩⟩

end RobustTools.Proof
