import WiderHalves.Gate.Proof.Counts
/-! # Servers gated by approvals: the theorems -/
namespace WiderHalves.Gate.Main

theorem static : Static := Gate.static
theorem adaptive : Adaptive := Gate.adaptive
theorem reads : Reads := Gate.reads
theorem counts : Counts := Gate.counts

end WiderHalves.Gate.Main
