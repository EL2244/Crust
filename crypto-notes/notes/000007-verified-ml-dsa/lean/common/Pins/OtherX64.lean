import Pins.Machine
set_option maxHeartbeats 0
namespace MlDsa.Pins
theorem quietX64 : (Probe.quiet false).all (test false fun u v => u = v ∧ .fault ∉ u) = true := by
  simp only [Probe.quiet, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel
theorem wildX64 : (Probe.wild false).all (test false fun u v => .fault ∈ u ∧ .fault ∈ v) = true := by
  simp only [Probe.wild, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel
end MlDsa.Pins
