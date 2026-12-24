import Aggregate.Decoder.Proof.Count
import Aggregate.Decoder.Statement.Routine

/-! # The decoder on a small word -/

namespace Aggregate.Decode.Small
open Aggregate.Iop Aggregate.Counted

/-- The field of four elements: 0, 1, ω and ω + 1 are the numbers 0 to 3. -/
def Four : Type := Fin 4
instance : DecidableEq Four := inferInstanceAs (DecidableEq (Fin 4))
instance (n : ℕ) : OfNat Four n := ⟨Fin.ofNat 4 n⟩
instance : Zero Four := ⟨0⟩
instance : One Four := ⟨1⟩
instance : Add Four := ⟨fun a b => Fin.ofNat 4 (a.val ^^^ b.val)⟩
instance : Sub Four := ⟨fun a b => a + b⟩
instance : Mul Four := ⟨fun a b => if a = 0 ∨ b = 0 then 0 else Fin.ofNat 4 ((a.val + b.val - 2) % 3 + 1)⟩

/-- The decoder for one column of two entries on four rows, at agreement 3. -/
def run (y : List Four) : Run Four (List (ℕ → Four)) :=
  routine [1, 2] (Fin.ofNat 4) 1 ⟨0, 1, 0, 0, 4, 0⟩ (1, 1, 3) fun r _ => y.getD r 0

/-- The values of 1 + ω X are 1, 3, 2, 0. With one of them changed, the routine lists the table 1, ω alone, by 129 products.
With two changed, it lists another table. -/
theorem decodes : let view (y : List Four) := (run y).val.map fun W => (W 0, W 1)
    view [1, 3, 2, 1] = [(1, 2)] ∧ (run [1, 3, 2, 1]).cost = 129 ∧ view [1, 3, 1, 1] = [(1, 0)] := by
  decide +kernel

end Aggregate.Decode.Small
