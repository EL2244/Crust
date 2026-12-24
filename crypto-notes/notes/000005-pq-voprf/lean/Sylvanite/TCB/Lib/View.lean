import Aeneas
import Sylvanite.TCB.Lib.Rust
/-! How a value of the Aeneas library is compared with TCB/Lib/Rust. -/
open Aeneas Aeneas.Std Result

namespace Lib

def uty (t : UScalarTy) : Rust.Ty := ⟨t.numBits, false⟩
def ity (t : IScalarTy) : Rust.Ty := ⟨t.numBits, true⟩
def uval {t : UScalarTy} (x : UScalar t) : Int := x.val

/-- r returns a value that reads as v if o is `some v`, and panics if o is `none`. It never diverges.
The readings in use are injective (`uval_inj`, `ival_inj`, `slice_values`, `array_values`, `vec_values`). -/
def Does {α β : Type} (r : Result α) (read : α → β) : Option β → Prop
  | some v => ∃ a, r = ok a ∧ read a = v
  | none => ∃ e, r = fail e

/-- The same for a mutable borrow. The write-back is compared on the values that `same` relates to the value lent:
all values for an element, those of equal length for a slice. -/
def DoesMut {α β γ δ : Type} (r : Result (α × (α → γ))) (read : α → β) (readOwner : γ → δ) (same : β → β → Prop) :
    Option (Rust.Borrow β δ) → Prop
  | some (v, back) => ∃ a f, r = ok (a, f) ∧ read a = v ∧ ∀ a', same (read a') v → readOwner (f a') = back (read a')
  | none => ∃ e, r = fail e

def sameLen {α : Type} (s t : List α) : Prop := s.length = t.length

/-- `clone` returns its argument, as built-in implementations do, and derived ones over such fields. -/
def Plain {α : Type} (c : core.clone.Clone α) : Prop := (∀ x, c.clone x = ok x) ∧ ∀ x y, c.clone_from x y = ok y

/-- A loop that runs its body finitely often from x and ends with r, a value or a panic. -/
inductive Ends {α β : Type} (body : α → Result (ControlFlow α β)) : α → Result β → Prop
  | done {x y} : body x = ok (.done y) → Ends body x (ok y)
  | panic {x e} : body x = fail e → Ends body x (fail e)
  | step {x x' r} : body x = ok (.cont x') → Ends body x' r → Ends body x r

end Lib
