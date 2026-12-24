-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinLines.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::hash::BIND_BYTES]
    Source: 'moulin/lines/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.hash.BIND_BYTES : Std.Usize := 192#usize

/-- [moulin_lines::hash::BIND]
    Source: 'moulin/lines/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.hash.BIND : Str := Rust.toStr "lines/bind"

/-- [moulin_lines::hash::bind]:
    Source: 'moulin/lines/src/hash.rs' -/
def _root_.moulin_lines.hash.bind
  (session : Slice Std.U8) (number : Array Std.U8 2#usize)
  (piece : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 hash.BIND_BYTES
  let s ← lift (Array.to_slice number)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ session, s, piece ]))
  let s2 ← moulin_core.hash.g hash.BIND s1
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s4) ← moulin_core.hash.Stream.fill s2 s3
  ok (deref_mut_back s4)

/-- [moulin_lines::hash::SIGNS]
    Source: 'moulin/lines/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.hash.SIGNS : Str := Rust.toStr "lines/signs"

/-- [moulin_lines::hash::signs]:
    Source: 'moulin/lines/src/hash.rs' -/
def _root_.moulin_lines.hash.signs
  (session : Slice Std.U8) (coin : Slice Std.U8) (direction : Std.U16)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 count
  let a ← lift (core.num.U16.to_le_bytes direction)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ session, coin, s ]))
  let s2 ← moulin_core.hash.g hash.SIGNS s1
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s4) ← moulin_core.hash.Stream.fill s2 s3
  ok (deref_mut_back s4)

/-- [moulin_lines::hash::PIECE_BYTES]
    Source: 'moulin/lines/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.hash.PIECE_BYTES : Std.Usize := 64#usize

/-- [moulin_lines::hash::PIECE]
    Source: 'moulin/lines/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.hash.PIECE : Str := Rust.toStr "lines/piece"

/-- [moulin_lines::hash::piece]:
    Source: 'moulin/lines/src/hash.rs' -/
def _root_.moulin_lines.hash.piece
  (session : Slice Std.U8) (seeds : Slice Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 hash.PIECE_BYTES
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let s ← lift (Array.to_slice (Array.make 2#usize [ session, seeds ]))
  let s1 ← moulin_core.hash.g hash.PIECE s
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) out
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s3) ← moulin_core.hash.Stream.fill s1 s2
  let v2 := deref_mut_back1 s3
  ok (deref_mut_back v2)

end moulin_lines
