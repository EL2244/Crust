import Graupel.Acyclic.Certificate.Proof.Rare
import Graupel.Acyclic.Certificate.Witness.Proof
/-! # The top theorems on bad keys, for Graupel with no key cycle -/
namespace Graupel.Acyclic.Certificate
theorem key_tails : Tails := tails
theorem bad_keys : Rare := rare
theorem bounds_met : Met := met
theorem bounds_left : Left := left
end Graupel.Acyclic.Certificate
