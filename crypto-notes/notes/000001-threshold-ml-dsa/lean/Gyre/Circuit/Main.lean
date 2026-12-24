import Gyre.Circuit.Proof.Prepares
import Gyre.Circuit.Proof.Generates
import Gyre.Circuit.Proof.Natural
import Gyre.Circuit.Proof.Finish
import Gyre.Circuit.Proof.Signs
import Gyre.Circuit.Proof.Reduce
import Gyre.Circuit.Proof.Seldom
import Gyre.Online.Main
/-! # Gyre's circuits over the arithmetic black box: the theorems -/
namespace Gyre.Circuit.Main

theorem prepares : Prepares := Circuit.prepares
theorem generates : Generates := Circuit.generates
theorem finishes : Finishes := Circuit.finishes
theorem signs : Signs := signs_of prepares generates Online.signs'
theorem natural : Natural := Circuit.natural
theorem reduces : Reduces := reduces_of prepares generates
theorem seldom : Seldom := Circuit.seldom
theorem unforgeable : Unforgeable := fun H E N L 𝒜 hN hL =>
  have starts := (reduces H E false 𝒜).2 N hN
  have bound := Online.unforgeable H E N L _ starts hL
  ⟨(reduces H E false 𝒜).1.trans_le bound.1, (reduces H E true 𝒜).1.trans_le bound.2, Online.asksOnce' _ L N _ starts⟩
end Gyre.Circuit.Main
