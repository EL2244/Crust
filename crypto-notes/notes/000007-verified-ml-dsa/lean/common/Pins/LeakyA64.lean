import Pins.Machine
set_option maxHeartbeats 0
namespace MlDsa.Pins
theorem leakyA64 : (Probe.leaky true).all (test true fun u v => u ≠ v ∧ .fault ∉ u ++ v) = true := by
  simp only [Probe.leaky, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel
end MlDsa.Pins
