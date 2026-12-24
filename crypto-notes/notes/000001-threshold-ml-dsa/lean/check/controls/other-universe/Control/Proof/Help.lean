import Mathlib.Logic.Small.Basic
import Mathlib.SetTheory.Cardinal.Order
import Control.Statement
universe u
class Control.Sized : Prop where out : ∀ α : Type u, Small.{0} α
def Control.sized : Control.Sized.{0} := ⟨fun _ => inferInstance⟩
theorem Control.no (h : Control.Sized.{1}) : False := not_small_type.{0,0} (h.out Type)
