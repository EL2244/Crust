import Problems.Types
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Lean.Grind FinSum Modular Classical
attribute [local instance] Semiring.natCast Ring.intCast

def upd {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else g x

end Problems
