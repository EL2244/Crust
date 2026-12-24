import Graupel.Flat.Proof.Floods.Asked
import Graupel.Flat.Proof.Floods.Hop
/-! # Flat Graupel: the hops Asked and Floods -/
namespace Graupel.Flat

theorem asked : Asked := Asks.holds
/-- The name floods belongs to the box. -/
theorem floods_hop : Floods := Floods.holds
end Graupel.Flat
