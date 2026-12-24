import Proof.Frodo.KeccakTerm

/-!
# Tests of the check of Keccak terms

Terms that `KT.eqvAllAt` accepts, among them a round with its rotations put off and two rounds, and
terms that it refuses. The kernel evaluates each check.
-/

namespace FrodoAsm.FrodoKeccakTermTests

open Frodo Frodo.KT

/-- The check at 127 atoms and 128 products. -/
def eqvAll (as bs : List KT) : Bool := eqvAllAt 128 256 as bs

/-- The check of two terms. -/
def eqv (a b : KT) : Bool := eqvAll [a] [b]

/-- The term with each rotation as two shifts, and each `bic` through a disjunction. -/
def recast : KT → KT
  | .xor a b => .xor (recast b) (recast a)
  | .bic a b => .not (.or (.not (recast a)) (recast b))
  | .rol a k => .or (.shl (recast a) k) (.shr (recast a) (64 - k))
  | t => t

/-- A round with every lane held rotated, before it and after it. -/
theorem round_held_rotated_eqv :
    eqvAll ((List.range 25).map (roundT atom (atom 25)))
      ((List.range 25).map fun i =>
        ror (rol (roundT (fun j => rol (rol (atom j) (j + 3)) (61 - j)) (atom 25) i) (i + 7))
          (i + 7)) = true := by
  decide +kernel

/-- A round of rotated lanes is the rotation of the round. -/
theorem round_commutes_with_rotation :
    eqvAll ((List.range 25).map fun i => rol (roundT atom (atom 25) i) 9)
      ((List.range 25).map (roundT (fun j => rol (atom j) 9) (rol (atom 25) 9))) = true := by
  decide +kernel

/-- Two rounds with constants, the second side in other operations. -/
theorem two_rounds_recast_eqv :
    eqvAllAt 32 160 ((List.range 25).map (roundT (roundT atom (const 1)) (const 0x8082)))
      ((List.range 25).map (roundT (fun j => recast (roundT atom (const 1) j)) (const 0x8082))) =
      true := by
  decide +kernel

/-- Rotations from shifts. -/
theorem rotations_from_shifts :
    eqvAll
      [or (shr (atom 1) 61) (shl (atom 1) 3), xor (xor (shl (atom 1) 1) (atom 2)) (shr (atom 1) 63)]
      [rol (atom 1) 3, xor (atom 2) (rol (atom 1) 1)] = true := by
  decide +kernel

/-- Two lanes of a round differ. -/
theorem distinct_round_lanes_differ :
    eqv (roundT atom (atom 25) 1) (roundT atom (atom 25) 2) = false := by decide +kernel

/-- The first lane without its constant differs. -/
theorem lane_without_constant_differs : eqv (roundT atom (atom 25) 0) (chiT atom 0) = false := by decide +kernel

/-- The order of the operands of `bic`, a rotation of one factor, and the count of a shift. -/
theorem bic_rotation_shift_errors_refused :
    (eqv (bic (atom 1) (atom 2)) (bic (atom 2) (atom 1)) ||
      eqv (rol (and (atom 1) (atom 2)) 1) (and (rol (atom 1) 1) (atom 2)) ||
      eqv (or (shl (atom 1) 3) (shr (atom 1) 62)) (rol (atom 1) 3)) = false := by
  decide +kernel

/-- An atom past the bound, a full table and lists of two lengths are refused. -/
theorem out_of_bound_inputs_refused :
    (eqv (atom 127) (atom 127) ||
      eqvAllAt 4 4 [and (atom 1) (atom 2)] [and (atom 1) (atom 2)] ||
      eqvAll [atom 1] []) = false := by
  decide +kernel

end FrodoAsm.FrodoKeccakTermTests
