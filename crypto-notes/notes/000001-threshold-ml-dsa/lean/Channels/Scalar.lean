import Channels.Proof.ScalarLaw
/-! The top theorems on the map from a draw to a scalar. -/
namespace Channels.Curve

theorem scalarReduces : Reduces := reduces
theorem scalarConverts : Converts := converts
theorem scalarNearUniform : NearUniform := near_uniform
theorem freshPoints : FreshPoints := fresh_points

end Channels.Curve
