import Common.Channels.Quantum.Proof.Top
import Common.Channels.Quantum.Proof.Deep
import Common.Channels.Quantum.Proof.Onward
import Common.Channels.Quantum.Proof.FigureMain
/-! # The theorems on channels against quantum adversaries -/
namespace Common.Channels.Quantum.Main

theorem gained : Gained := gained_of_ends ends passing
theorem realizes : Realizes := realizes_of_gained (gained_of_ends ends passing)
theorem counted : Counted := counted_of_gained (gained_of_ends ends passing)
theorem deep : Deep := deep_of_ends ends
theorem named : Named := Quantum.named
theorem onward : Onward := Onward.holds
theorem figure : Figure := Quantum.figure
theorem linear : Linear := Quantum.linear
theorem deep_figure : DeepFigure := deepFigure_holds
theorem deep_linear : DeepLinear := deepLinear_holds
end Common.Channels.Quantum.Main
