import Graupel.Moves.Proof.RareCca
import Graupel.Moves.Proof.RareFresh
import Graupel.Moves.Proof.RareKey
import Graupel.Moves.Proof.RareTag
import Graupel.Moves.Proof.RareWrapEnd
/-! # The first rare event on the stores has small chance -/
namespace Graupel.Reshare.Moves
theorem rarely : Rarely :=
  Rare.rarely_of Rare.coins Rare.keys Rare.capsules Rare.failures Rare.twins Rare.tags Rare.nonces Rare.zeros
end Graupel.Reshare.Moves
