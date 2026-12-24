-- Written by code/translate.sh from the crate aggregate-registry. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Registry.Types
import Rust.Registry.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_registry

variable [X : Ext]

/-- [aggregate_registry::hash::absorb]: loop body 0:
    Source: 'aggregate/registry/src/hash.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.hash.absorb_loop.body
  (words : Slice Std.U64) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let i1 ← «from» + i
    let i2 := Slice.len words
    let i3 ←
      if i1 < i2
      then do
           let i4 ← «from» + i
           Slice.index_usize words i4
      else ok 0#u64
    let a ← Array.update state i i3
    ok (cont (iter1, a))

/-- [aggregate_registry::hash::absorb]: loop 0:
    Source: 'aggregate/registry/src/hash.rs' -/
@[rust_loop]
def _root_.aggregate_registry.hash.absorb_loop
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 25#usize)
  (words : Slice Std.U64) («from» : Std.Usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => hash.absorb_loop.body words «from» iter1 state1)
    (iter, state)

/-- [aggregate_registry::hash::absorb]:
    Source: 'aggregate/registry/src/hash.rs' -/
def _root_.aggregate_registry.hash.absorb
  (state : Array Std.U64 25#usize) (words : Slice Std.U64) («from» : Std.Usize)
  :
  Result (Array Std.U64 25#usize)
  := do
  let state1 ←
    hash.absorb_loop { start := 0#usize, «end» := 16#usize } state words «from»
  let state2 ← Array.update state1 16#usize 0#u64
  mldsa.keccak.keccak_p state2 12#usize

/-- [aggregate_registry::hash::hash]: loop body 0:
    Source: 'aggregate/registry/src/hash.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.hash.hash_loop0.body
  (salt : Array Std.U64 7#usize) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let i1 ← Array.index_usize salt i
    let i2 ← 17#usize + i
    let a ← Array.update state i2 i1
    ok (cont (iter1, a))

/-- [aggregate_registry::hash::hash]: loop 0:
    Source: 'aggregate/registry/src/hash.rs' -/
@[rust_loop]
def _root_.aggregate_registry.hash.hash_loop0
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U64 7#usize)
  (state : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => hash.hash_loop0.body salt iter1 state1)
    (iter, state)

/-- [aggregate_registry::hash::hash]: loop body 1:
    Source: 'aggregate/registry/src/hash.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.hash.hash_loop1.body
  (words : Slice Std.U64) (state : Array Std.U64 25#usize) («from» : Std.Usize)
  :
  Result (ControlFlow ((Array Std.U64 25#usize) × Std.Usize) (Array Std.U64
    25#usize))
  := do
  let i := Slice.len words
  if «from» < i
  then
    let state1 ← hash.absorb state words «from»
    let from1 ← «from» + 16#usize
    ok (cont (state1, from1))
  else ok (done state)

/-- [aggregate_registry::hash::hash]: loop 1:
    Source: 'aggregate/registry/src/hash.rs' -/
@[rust_loop]
def _root_.aggregate_registry.hash.hash_loop1
  (words : Slice Std.U64) (state : Array Std.U64 25#usize) («from» : Std.Usize)
  :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (state1, from1) => hash.hash_loop1.body words state1 from1)
    (state, «from»)

/-- [aggregate_registry::hash::hash]:
    Source: 'aggregate/registry/src/hash.rs' -/
def _root_.aggregate_registry.hash.hash
  (words : Slice Std.U64) (domain : Std.U64) (tag : Std.U64)
  (salt : Array Std.U64 7#usize) :
  Result (Array Std.U64 7#usize)
  := do
  let state := Array.repeat 25#usize 0#u64
  let state1 ←
    hash.hash_loop0 { start := 0#usize, «end» := 6#usize } salt state
  let i ← domain <<< 16#i32
  let i1 ← tag + i
  let i2 := Slice.len words
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← i3 <<< 40#i32
  let i5 ← i1 + i4
  let state2 ← Array.update state1 23#usize i5
  let i6 ← Array.index_usize salt 6#usize
  let state3 ← Array.update state2 24#usize i6
  let state4 ← hash.absorb state3 words 0#usize
  let state5 ← hash.hash_loop1 words state4 16#usize
  let i7 ← Array.index_usize state5 0#usize
  let i8 ← Array.index_usize state5 1#usize
  let i9 ← Array.index_usize state5 2#usize
  let i10 ← Array.index_usize state5 3#usize
  let i11 ← Array.index_usize state5 4#usize
  let i12 ← Array.index_usize state5 5#usize
  let i13 ← Array.index_usize state5 6#usize
  ok (Array.make 7#usize [ i7, i8, i9, i10, i11, i12, i13 ])

end aggregate_registry
