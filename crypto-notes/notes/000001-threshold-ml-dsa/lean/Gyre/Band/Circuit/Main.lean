import Gyre.Band.Circuit.Proof.Prepares
import Gyre.Band.Circuit.Proof.Natural
import Gyre.Band.Circuit.Proof.Signs
import Gyre.Band.Circuit.Proof.Reduce
import Gyre.Band.Circuit.Proof.Seldom
import Gyre.Circuit.Proof.Generates
import Gyre.Band.Main
/-! # The circuit with wide masks over the arithmetic black box: the theorems -/
namespace Gyre.Band.Circuit.Main

theorem prepares : Prepares := Circuit.prepares
theorem finishes : Finishes := Circuit.finishes
theorem signs : Signs := signs_of prepares Gyre.Circuit.generates Band.signs'
theorem natural : Natural := Circuit.natural
theorem reduces : Reduces := reduces_of prepares Gyre.Circuit.generates
theorem seldom : Seldom := Circuit.seldom
theorem unforgeable : Unforgeable := fun H E N L 𝒜 hN hL =>
  have starts := (reduces H E false 𝒜).2 N hN
  have bound := Band.unforgeable H E N L _ starts hL
  ⟨(reduces H E false 𝒜).1.trans_le bound.1, (reduces H E true 𝒜).1.trans_le bound.2, Band.asksOnce' _ L N _ starts⟩
end Gyre.Band.Circuit.Main
