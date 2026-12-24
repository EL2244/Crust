-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeParts.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : rime.Ext]

/-- [rime::parts::level]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.level (set : Std.U8) : Result params.Level := do
  let suite ←
    if set = 65#u8
    then ok params.Suite.Masked65
    else ok params.Suite.Masked87
  let o ← params.Row.find suite 2#u16 2#u16
  let r ←
    core.option.Option.expect o (Rust.toStr "both suites have a row for 2 of 2")
  ok r.level

/-- [rime::parts::{rime::parts::Vector}::zero]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.Vector.zero (set : Std.U8) : Result parts.Vector := do
  let l ← parts.level set
  let w ← arith.zero l
  ok w

/-- [rime::parts::{rime::parts::Vector}::one]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.Vector.one
  (self : parts.Vector) : Result (Slice (Array Std.I32 256#usize)) := do
  ok (alloc.vec.Vec.deref (arith.Pair.one self))

/-- [rime::parts::{rime::parts::Vector}::two]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.Vector.two
  (self : parts.Vector) : Result (Slice (Array Std.I32 256#usize)) := do
  ok (alloc.vec.Vec.deref (arith.Pair.two self))

/-- [rime::parts::{rime::parts::Vector}::parts]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.Vector.parts
  (self : parts.Vector) :
  Result (((Slice (Array Std.I32 256#usize)) × (Slice (Array Std.I32
    256#usize))) × (((Slice (Array Std.I32 256#usize)) × (Slice (Array Std.I32
    256#usize))) → parts.Vector))
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut (arith.Pair.one self))
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut (arith.Pair.two self))
  let back :=
    fun p =>
      let (s2, s3) := p
      let v := deref_mut_back s2
      let v1 := deref_mut_back1 s3
      ({ one := v, two := v1 } : arith.Pair)
  ok ((s, s1), back)

/-- [rime::parts::times]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.times
  (set : Std.U8) (c : Array Std.I32 256#usize) (share1 : parts.Vector) :
  Result parts.Vector
  := do
  let l ← parts.level set
  let w ← arith.times l c share1
  ok w

/-- [rime::parts::trials]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.trials (z : Std.U64) : Result (Array Std.U64 64#usize) := do
  accept.trials z

/-- [rime::parts::energy]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.energy (w : parts.Vector) : Result Std.I64 := do
  accept.energy w

/-- [rime::parts::exponent]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.exponent
  (den : Std.U64) (ln_mz : Std.U64) (nonce : parts.Vector) (w : parts.Vector)
  (energy : Std.I64) :
  Result Std.I64
  := do
  accept.exponent den ln_mz nonce w energy

/-- [rime::parts::accept]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.accept
  (trials : Array Std.U64 64#usize) (e : Std.I64)
  (words : Array Std.U64 64#usize) :
  Result Bool
  := do
  accept.accept trials e words

/-- [rime::parts::key_check]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.key_check
  (set : Std.U8) (nb : Std.U32) (nom : Std.U64) (tilt : Std.I64)
  (off : Std.I64) (share1 : parts.Vector) :
  Result Bool
  := do
  let l ← parts.level set
  keycheck.key_check l nb nom tilt off share1

/-- [rime::parts::scaled]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime.parts.scaled (set : Std.U8) (x : parts.Vector) : Result parts.Vector := do
  let level ← parts.level set
  let v ← arith.zeros level.l
  let v1 ← arith.zeros level.k
  let out ← arith.add_scaled 1#i32 x { one := v, two := v1 }
  let w ← wipe.Wiped.new arith.Pair.Insts.ZeroizeZeroize out
  ok w

end rime
