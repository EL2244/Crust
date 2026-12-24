import Refine.Digest.Statement.Games

/-! # The table of streams, from the code's own calls

The games draw the table of streams uniformly. Here the table is what matrix.stream returns at each address, with one uniform
function in the place of SHA-512. So the claim fails if two addresses or two blocks share an input, or if a block is read twice. -/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std aggregate_digest Common Classical

/-- A function on inputs of 144 bytes, the length of a frame. -/
abbrev OnFrames := (Fin 144 → Fin 256) → Fin 64 → Fin 256
/-- The call that leaves the code answers from H, on the first 144 bytes of its input. -/
def answering (H : OnFrames) : Ext := ⟨fun s => .ok (Rust.arr 64#usize (H (Rust.fixed 144 s.val)))⟩
/-- The bytes that the code returns at each address. -/
def streamed (H : OnFrames) (α : Fin 8 → Fin 256) : StreamBytes := fun i =>
  Rust.byte (okOr (@matrix.stream (answering H) (Rust.arr 8#usize α)) (.repeat _ 0#u8)).val[i.val]!
/-- **The code's table is uniform.** -/
def Raw : Prop := (unif OnFrames).map streamed = unif (codeDigest (Fin 8 → Fin 256)).Table

end Refine.Digest
