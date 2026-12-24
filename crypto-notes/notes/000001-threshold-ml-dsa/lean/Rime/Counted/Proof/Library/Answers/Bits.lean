import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Bytes.Encode
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace Rime.Counted.Library.Programs.Ans
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Rime.Counted.Library.Named.Byte (integer_le)
variable {a b m m' x y k n : ℕ}

theorem body_eq : ∀ y : Bytes, Cost.body y = integer y
  | [] => rfl
  | b :: y => by have := body_eq y; simp only [Cost.body, integer, List.map_cons, Nat.ofDigits_cons, List.foldr_cons] at *; rw [this]
theorem ofFn_le (n x : ℕ) : List.ofFn (fun i : Fin n => Fin.ofNat 256 (x / 256 ^ i.val)) = le n x := by
  apply List.ext_getElem <;> simp [le]
theorem body_le (h : x < 2 ^ (8 * n)) : Cost.body (le n x) = x := by rw [body_eq, integer_le, Cost.pow8, Nat.mod_eq_of_lt h]

end Rime.Counted.Library.Programs.Ans
