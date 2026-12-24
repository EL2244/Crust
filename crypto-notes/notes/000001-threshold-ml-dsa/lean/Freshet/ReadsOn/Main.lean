import Freshet.ReadsOn.Proof
import Freshet.Dealing.Opened
namespace Freshet.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Freshet.Dealing.Opened.unnumberedUnforgeable
theorem met : Met := fun _ h =>
  have v k m σ := (Common.Prog.Calls.accepts (k := 1) (fun x => .call_one x) 55 k m σ).mono h
  ⟨fun _ _ _ _ _ _ _ => v .., fun _ _ _ _ _ _ _ _ _ _ => v ..⟩
theorem marks : Marks := fun _ _ _ => and_iff_right rfl
end Freshet.ReadsOn.Main
