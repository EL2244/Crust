import Graupel.Statement.Coarse
import Graupel.Turns.Count.Statement
/-! # Graupel with tokens: the rest of a row, and the places of a token

The size of the crew fixes the bits of w and the guard on z. The places of a token and the bound of its test are in Graupel/Turns/Count/Statement. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Common

/-- A crew of T members opens w on 14 - drop T bits: 9, 10, 11, 12 or 14. -/
def drop (T : ℕ) : Fin 6 := if T ≤ 3 then 5 else if T ≤ 13 then 4 else if T ≤ 30 then 3 else if T ≤ 67 then 2 else 0
/-- It opens z modulo 2 ^ g q, for a guard g of 5 to 8 in form 1. Form 3 opens z modulo q. -/
def guard (exact : Bool) (T : ℕ) : Fin 9 :=
  if exact then 0 else if T ≤ 2 then 5 else if T ≤ 9 then 6 else if T ≤ 37 then 7 else 8
abbrev Response (g : Fin 9) := Vec 5 (ZMod (q * 2 ^ g.val))
instance (g : Fin 9) : NeZero (q * 2 ^ g.val) := ⟨by unfold q; positivity⟩
/-- The token of member j at its own places of the lock, in the order of the crew A, and 0 at all other places. -/
def ownPlaces (A : Finset Party) (j : Party) (tk : Token #A) (π : ℕ) : ℕ :=
  let start := places #A * #{i ∈ A | i < j}
  if h : start ≤ π ∧ π - start < places #A then (tk ⟨π - start, h.2⟩).val else 0
/-- The top seven of eleven bits, rounded. -/
def topBits (x : ZMod (2 ^ 11)) : ZMod 128 := ((x + 8).val / 16 : ℕ)
/-- The Lagrange weight of member j at 0, modulo q. -/
def weight (A : Finset Party) (j : Party) : Fq :=
  ∏ k ∈ A.erase j, ((k.val + 1 : ℕ) : Fq) * (((k.val + 1 : ℕ) : Fq) - ((j.val + 1 : ℕ) : Fq))⁻¹
end Graupel.Turns.Whole
