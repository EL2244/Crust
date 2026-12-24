import Pins.Machine
set_option maxHeartbeats 0
namespace MlDsa.Pins
theorem quietA64 : (Probe.quiet true).all (test true fun u v => u = v ∧ .fault ∉ u) = true := by
  simp only [Probe.quiet, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel
theorem wildA64 : (Probe.wild true).all (test true fun u v => .fault ∈ u ∧ .fault ∈ v) = true := by
  simp only [Probe.wild, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel
end MlDsa.Pins
