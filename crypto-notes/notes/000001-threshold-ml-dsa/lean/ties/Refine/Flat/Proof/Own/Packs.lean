import Rust.Std.Spec
/-! # Where a loop that carries the reader keeps its range -/
namespace Refine.Flat.Code
open Rust
variable {A B C D : Type}

/-- The state of a loop with its range, and the range of such a state. -/
abbrev pack2 (it : Span) (w : A × B) := (w.1, w.2, it)
@[inherit_doc pack2]
abbrev span2 (x : A × B × Span) : Span := x.2.2
@[inherit_doc pack2]
abbrev pack3 (it : Span) (w : A × B × C) := (w.1, w.2.1, w.2.2, it)
@[inherit_doc pack2]
abbrev span3 (x : A × B × C × Span) : Span := x.2.2.2
@[inherit_doc pack2]
abbrev pack4 (it : Span) (w : A × B × C × D) := (w.1, w.2.1, w.2.2.1, w.2.2.2, it)
@[inherit_doc pack2]
abbrev span4 (x : A × B × C × D × Span) : Span := x.2.2.2.2

end Refine.Flat.Code
