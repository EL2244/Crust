import Graupel.Flat.Proof.Peeks.Block
import Graupel.Flat.Proof.Peeks.Join
import Graupel.Flat.Proof.Peeks.One
/-! # Flat Graupel: the value that a false key opens is nearly uniform -/
namespace Graupel.Flat.Signer

theorem peeks_holds : Peeks := Peeking.peeks_of Peeking.splits Peeking.oneUse
end Graupel.Flat.Signer
