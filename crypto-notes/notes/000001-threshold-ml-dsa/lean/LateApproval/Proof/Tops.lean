import LateApproval.Proof.Tops.Glue
import LateApproval.Proof.Gate.Three
import LateApproval.Proof.Gate.Two
import LateApproval.Proof.Gate.Wire
import LateApproval.Proof.Gate.TwoWire

/-! # The theorems over the ideal steps and on messages, from the bounds with no gate -/
namespace LateApproval

theorem Three.coreLate_of (core : Three.Core) : Three.CoreLate := fun p C C' Q A h m ok hC hf hQ calls =>
  (Three.but_le (Ends.mono (Three.released_late ok hC hf A) fun _ e => e _)).trans (core p C C' Q A h m ok hC hf hQ calls)
theorem Three.unforgeable_of (core : Three.Core) : Three.Unforgeable := Three.unforgeable_from Three.orders core
theorem Three.Wire.unforgeable_of (core : Three.CoreLate) (tr : Three.Wire.Translates) : Three.Wire.Unforgeable :=
  Three.Wire.unforgeable_from Three.Wire.holds core tr
theorem Two.coreLate_of (core : Two.Core) : Two.CoreLate := fun p C C' Q A h m ok hC hf hQ calls =>
  (Two.but_le (Ends.mono (Two.released_late ok hC hf A) fun _ e => e _)).trans (core p C C' Q A h m ok hC hf hQ calls)
theorem Two.unforgeable_of (core : Two.Core) : Two.Unforgeable := Two.unforgeable_from Two.orders core
theorem Two.Wire.unforgeable_of (core : Two.CoreLate) (tr : Two.Wire.Translates) : Two.Wire.Unforgeable :=
  Two.Wire.unforgeable_from Two.Wire.holds core tr

end LateApproval
