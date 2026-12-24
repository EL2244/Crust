import Graupel.Adaptive.Keygen.Proof.RoundsBack.All
/-! # Graupel with no dealer under adaptive corruption, on real messages: the guess leaves the term on key-only forgery -/
namespace Graupel.Adaptive.Keygen.MessagesBack
theorem unforgeable : RoundsBack.WayBack := RoundsBack.claims.1
theorem from_standard : RoundsBack.FromStandard := RoundsBack.claims.2
theorem filters : RoundsBack.Filters := RoundsBack.filters
theorem costs : RoundsBack.Costs := RoundsBack.costs
theorem figures : RoundsBack.Figures := RoundsBack.figures
end Graupel.Adaptive.Keygen.MessagesBack
