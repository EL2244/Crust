import Graupel.Keygen.Joins.Proof.Sides.Counts
import Graupel.Keygen.Joins.Proof.Sides.Join
import Graupel.Keygen.Joins.Proof.Sides.Middle
import Graupel.Keygen.Joins.Proof.Sides.Tables
/-! # Resharing beside a second PRF: the theorem -/
namespace Graupel.Reshare.Joins.Sides
theorem unforgeable : Unforgeable := unforgeable_of tables counts middle
end Graupel.Reshare.Joins.Sides
