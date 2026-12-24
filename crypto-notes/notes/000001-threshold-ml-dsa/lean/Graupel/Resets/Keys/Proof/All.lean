import Graupel.Resets.Keys.Proof.Clear
import Graupel.Resets.Keys.Proof.Counts
import Graupel.Resets.Keys.Proof.Entered
import Graupel.Resets.Keys.Proof.Gates
import Graupel.Resets.Keys.Proof.HopPads
import Graupel.Resets.Keys.Proof.HopSeals
import Graupel.Resets.Keys.Proof.HopToss
import Graupel.Resets.Keys.Proof.Imitated
import Graupel.Resets.Keys.Proof.JoinTop
import Graupel.Resets.Keys.Proof.Mirrors
import Graupel.Resets.Keys.Proof.Numbers
import Graupel.Resets.Keys.Proof.Outer
import Graupel.Resets.Keys.Proof.Waits
/-! # Graupel under copies, after influenced keys: all hops -/
namespace Graupel.Resets.After
theorem hops : Hops := ⟨outer, mirrors, later, cleared, fronted, imitated, hinted, entered, gates_le, seals_le, waits_le, tosses_le,
  padding, joins_le, Adaptive.After.paid, Adaptive.After.ranged, Adaptive.After.smudged⟩
end Graupel.Resets.After
