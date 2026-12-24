import Quant.PinDef
import Pins.SignerDef
import Complete.PermStmt
/-! Paths of solvers, and the bound of AnswersP as a number. -/
namespace MlDsa.Quant
open Skel Skel.Q
variable {X X' Y Q Q' A α : Type} {R : Reg X Y} {R' : Reg X' Y}

/-- No call on any path writes entries over the oracle. -/
def Unwritten (T : QP R Q A α) : Prop := ∀ l, Path true T l → ∀ u, .inr u ∈ l → u = []
/-- For each path of T' there is one of T with at least as many queries and calls. -/
def Shorter (T' : QP R' Q' A α) (T : QP R Q A α) : Prop := ∀ l', Path false T' l' → ∃ l, Path false T l ∧ l'.length ≤ l.length
end MlDsa.Quant

namespace MlDsa.Signer.Test
/-- For q calls of π, k keys and n further calls on ℓ bytes in all, with a calls of π for each entry. -/
def missP (a q k n ℓ : Nat) : Rat := let N : Rat := (q + a * (k + n) + ℓ / 136 + 1 : Nat); miss (4 * q) k n + (N / 2 ^ 254 + N ^ 2 / 2 ^ 509)
end MlDsa.Signer.Test
