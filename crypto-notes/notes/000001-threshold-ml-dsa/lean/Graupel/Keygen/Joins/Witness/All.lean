import Graupel.Keygen.Joins.Witness.EngineClaims
import Graupel.Keygen.Joins.Witness.WireClaims
import Graupel.Keygen.Joins.Witness.IdealClaims
/-! # The games with a later game: the witnesses and the controls, proved -/
namespace Graupel.Keygen.Joins.Control
theorem witnesses : Witnesses := ⟨Whole.Joins.Relay.same, Whole.Joins.Relay.hands, Whole.Joins.Relay.won,
  Links.Joins.Relay.same, Links.Joins.Relay.hands, Links.Joins.Relay.won, agree, spreads⟩
theorem controls : Controls := ⟨Whole.Joins.Relay.noOwnList, Whole.Joins.Relay.noSharing, Links.Joins.Relay.noEchoes, tested, reads, passable⟩
end Graupel.Keygen.Joins.Control
