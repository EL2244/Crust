import Graupel.Statement.Reductions.Engine
/-! # Graupel's circuit: the factor π of the plaintext prime 769

The file gives π as an element of `RingSk`. It divides P = 769. It is prime in ℤ[ζ₅] but not in `RingSk`, which modulo
π is a product of 15,360 fields of P ^ 2 elements. Plaintexts of the evaluation lie in `RingSk` modulo π or modulo π ^
4. The Lean text writes `tp` for π. -/
noncomputable section
namespace Graupel.Proof.Rows
open Classical Finset Function
open Graupel.RingOk (X zeta7 zeta11)
open Graupel (Site)

/-- The element of `RingSk` with the coordinates `t a` on the powers ζ₅ ^ (2 ^ a), for a below 4. -/
def five (t : Zeta5) : RingSk := ∑ a, t a • RingSk.zeta5 ^ 2 ^ a.val
/-- The element π, whose product with its image under ζ₅ ↦ ζ₅² is -769. -/
def tp : RingSk := five Graupel.tp

end Graupel.Proof.Rows
