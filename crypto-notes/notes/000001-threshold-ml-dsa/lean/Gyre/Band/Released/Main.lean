import Gyre.Band.Released.Proof.Top
import Gyre.Band.Main
/-! # Released signatures with wide masks: the theorems -/
namespace Gyre.Band.Released

theorem reduces' : Reduces := reduces
theorem unforgeable : Unforgeable := unforgeable_of Band.unforgeable
end Gyre.Band.Released
