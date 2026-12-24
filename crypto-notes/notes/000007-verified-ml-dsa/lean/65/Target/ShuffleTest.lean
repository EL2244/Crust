import Target.ShuffleLevel
/-! The maps are run at their real sizes, on rounds and draws from a fixed formula. Tests; no theorem uses them. -/
namespace MlDsa.Target.Test
open Quant.Cnt (Key)
abbrev Cell := Ball × Fin cells
def rounds : List (Round (total Cell * depth)) := (List.range 14336).map fun t =>
  (.ofNat _ ((3 ^ 400 + t) ^ 2), fun x => (x.val * x.val + t) % 1000003 % 2 = 1)
/-- The size of a cell as fromTable gives it, by bisection. -/
def find (u lo : Nat) : Nat → Nat
  | 0 => lo
  | b + 1 => find u (if known (lo + 2 ^ b) ≤ u then lo + 2 ^ b else lo) b
def size (c : Cell) : Nat := 62 * 2 ^ 18 + find ((rank c + 5 ^ 500) ^ 2 % 2 ^ 832) 0 19
def key (n : Nat) : Key := fun i => .ofNat 256 (n * i + 1)
#guard (List.range 20).all fun n => (back (T := Key) 157 rounds size (forth 157 rounds size (key n))).map rank = some (rank (key n))
#guard (List.range 20).all fun n => rank (unrank (7 ^ 60 + n) : Ball) = 7 ^ 60 + n
#guard table.size = 2 ^ 19 + 2 ∧ 2 ^ 832 - known (2 ^ 19 + 1) < 2 ^ 20 ∧ 2 ^ 832 / 2 - known (2 ^ 18) < 2 ^ 832 / 1000
end MlDsa.Target.Test
