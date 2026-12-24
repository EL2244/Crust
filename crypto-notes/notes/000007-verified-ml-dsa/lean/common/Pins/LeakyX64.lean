import Pins.Machine
set_option maxHeartbeats 0
namespace MlDsa.Pins
theorem leakyX64 : (Probe.leaky false).all (test false fun u v => u ≠ v ∧ .fault ∉ u ++ v) = true := by
  simp only [Probe.leaky, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel
end MlDsa.Pins
