import Rust.Std.Spec
/-! # Where a loop that carries the reader keeps its range -/
namespace Refine.FlatRegistered.Code
open Rust
variable {A B C D : Type}

/-- The state of a loop with its range, and the range of such a state. -/
abbrev pack2 (it : Span) (w : A × B) := (it, w)
@[inherit_doc pack2]
abbrev span2 (x : Span × A × B) : Span := x.1
@[inherit_doc pack2]
abbrev pack3 (it : Span) (w : A × B × C) := (it, w)
@[inherit_doc pack2]
abbrev span3 (x : Span × A × B × C) : Span := x.1
@[inherit_doc pack2]
abbrev pack4 (it : Span) (w : A × B × C × D) := (it, w)
@[inherit_doc pack2]
abbrev span4 (x : Span × A × B × C × D) : Span := x.1

end Refine.FlatRegistered.Code
