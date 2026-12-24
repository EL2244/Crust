-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.GlazeKeygen.Funs.ZeroizeSrcLib
import Rust.PingoKeys.Models
import Rust.Std.Extra.TryReserve
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::absorb]:
    Source: 'glaze/keygen/src/lib.rs' -/
def absorb
  (x : mldsa.keccak.Xof) (parts : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let x1 ← mldsa.keccak.Xof.absorb x s
    let i1 ← «from» + 1#usize
    absorb x1 parts i1
  else ok x
partial_fixpoint

/-- [glaze_keygen::hash]:
    Source: 'glaze/keygen/src/lib.rs' -/
def hash
  (label : Str) (parts : Slice (Slice Std.U8)) : Result mldsa.keccak.Xof := do
  let s ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.labelled s
  absorb x parts 0#usize

/-- [glaze_keygen::named]:
    Source: 'glaze/keygen/src/lib.rs' -/
def named (set : Std.U32) : Result (Array Std.U8 8#usize) := do
  let i ← lift (UScalar.cast .U64 set)
  ok (core.num.U64.to_le_bytes i)

/-- [glaze_keygen::secret]:
    Source: 'glaze/keygen/src/lib.rs' -/
def secret
  (N : Std.Usize) (x : mldsa.keccak.Xof) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← mldsa.keccak.Xof.finish x
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a2 := index_mut_back s2
  ok (deref_mut_back a2)

/-- [glaze_keygen::space]:
    Source: 'glaze/keygen/src/lib.rs' -/
def space
  (T : Type) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec T) pingo.Abort)
  := do
  let (r, out) ←
    alloc.vec.Vec.try_reserve_exact Global (alloc.vec.Vec.new T) count
  let b ← core.result.Result.is_ok r
  if b
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_keygen::room]:
    Source: 'glaze/keygen/src/lib.rs' -/
def room
  {T : Type} (corecloneCloneInst : core.clone.Clone T) (zeroizeZeroizeInst :
  zeroize.Zeroize T) (count : Std.Usize) (zero : T) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec T)) pingo.Abort)
  := do
  let r ← space T count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let val1 ← alloc.vec.Vec.resize corecloneCloneInst val count zero
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        zeroizeZeroizeInst) val1
    ok (core.result.Result.Ok z)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec T)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_keygen::STACK]
    Source: 'glaze/keygen/src/lib.rs' -/
@[global_simps, irreducible] def STACK : Result Std.Usize := 1#usize <<< 18#i32

/-- [glaze_keygen::{impl glaze_keygen::Workers for glaze_keygen::Alone}::count]:
    Source: 'glaze/keygen/src/lib.rs' -/
def _root_.glaze_keygen.Alone.Insts.Glaze_keygenWorkers.count
  (self : Alone) : Result Std.Usize := do
  ok 1#usize

/-- Trait implementation: [glaze_keygen::{impl glaze_keygen::Workers for glaze_keygen::Alone}]
    Source: 'glaze/keygen/src/lib.rs' -/
@[reducible]
def _root_.glaze_keygen.Alone.Insts.Glaze_keygenWorkers : Workers Alone := {
  count := Alone.Insts.Glaze_keygenWorkers.count
}

/-- [glaze_keygen::PARTS]
    Source: 'glaze/keygen/src/lib.rs' -/
@[global_simps, irreducible] def PARTS : Result Std.Usize := 1#usize <<< 8#i32

/-- [glaze_keygen::part_count]:
    Source: 'glaze/keygen/src/lib.rs' -/
def part_count (named1 : Std.Usize) : Result Std.Usize := do
  if named1 = 0#usize
  then ok 1#usize
  else let i ← PARTS
       if named1 > i
       then PARTS
       else ok named1

/-- [glaze_keygen::number]:
    Source: 'glaze/keygen/src/lib.rs' -/
def number (i : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i1 ← lift (UScalar.cast .U16 i)
  ok (core.num.U16.to_le_bytes i1)

/-- [glaze_keygen::absorb_sums]: loop body 1:
    Source: 'glaze/keygen/src/lib.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.absorb_sums_loop0_loop0.body
  (sums : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bytes : zeroize.Zeroizing (Array Std.U8 1024#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 1024#usize))) (zeroize.Zeroizing (Array Std.U8 1024#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some c =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 1024#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let i ← 4#usize * c
    let i1 ← 4#usize * c
    let i2 ← i1 + 4#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i, «end» := i2 }
    let a1 ← Slice.index_usize sums j
    let i3 ← Array.index_usize a1 c
    let i4 ← lift (IScalar.hcast .U32 i3)
    let a2 ← lift (core.num.U32.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a2)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a3 := index_mut_back s2
    let bytes1 := deref_mut_back a3
    ok (cont (iter1, bytes1))

/-- [glaze_keygen::absorb_sums]: loop 1:
    Source: 'glaze/keygen/src/lib.rs' -/
@[rust_loop]
def absorb_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I32 256#usize))
  (bytes : zeroize.Zeroizing (Array Std.U8 1024#usize)) (j : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 1024#usize))
  := do
  loop
    (fun (iter1, bytes1) => absorb_sums_loop0_loop0.body sums j iter1 bytes1)
    (iter, bytes)

/-- [glaze_keygen::absorb_sums]: loop body 0:
    Source: 'glaze/keygen/src/lib.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.absorb_sums_loop0.body
  (sums : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (bytes : zeroize.Zeroizing (Array Std.U8 1024#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof ×
    (zeroize.Zeroizing (Array Std.U8 1024#usize))) mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let bytes1 ←
      absorb_sums_loop0_loop0 { start := 0#usize, «end» := 256#usize } sums
        bytes j
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 1024#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1, bytes1))

/-- [glaze_keygen::absorb_sums]: loop 0:
    Source: 'glaze/keygen/src/lib.rs' -/
@[rust_loop]
def absorb_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (sums : Slice (Array Std.I32 256#usize))
  (bytes : zeroize.Zeroizing (Array Std.U8 1024#usize)) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1, bytes1) => absorb_sums_loop0.body sums iter1 x1 bytes1)
    (iter, x, bytes)

/-- [glaze_keygen::absorb_sums]:
    Source: 'glaze/keygen/src/lib.rs' -/
def absorb_sums
  (x : mldsa.keccak.Xof) (sums : Slice (Array Std.I32 256#usize)) :
  Result mldsa.keccak.Xof
  := do
  let a := Array.repeat 1024#usize 0#u8
  let bytes ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 1024#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i := Slice.len sums
  absorb_sums_loop0 { start := 0#usize, «end» := i } x sums bytes

/-- [glaze_keygen::drawn]:
    Source: 'glaze/keygen/src/lib.rs' -/
def drawn
  (salt : Array Std.U8 64#usize) (i : Std.Usize)
  (common : Slice (Array Std.I32 256#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice salt)
  let a ← number i
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let x ← hash (Rust.toStr "glaze/key-drawn") s2
  let x1 ← absorb_sums x common
  secret 32#usize x1

/-- [glaze_keygen::same]: loop body 0:
    Source: 'glaze/keygen/src/lib.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (d : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [glaze_keygen::same]: loop 0:
    Source: 'glaze/keygen/src/lib.rs' -/
@[rust_loop]
def same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => same_loop.body a b iter1 d1)
    (iter, d)

/-- [glaze_keygen::same]:
    Source: 'glaze/keygen/src/lib.rs' -/
def same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let d ← same_loop { start := 0#usize, «end» := i } a b 0#u8
  let i1 ← core.hint.black_box d
  ct.open core.core.marker.CopyBool (i1 = 0#u8)

end glaze_keygen
