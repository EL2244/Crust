-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Challenge
import Rust.Nilas.Funs.Commit
import Rust.Nilas.Funs.Params
import Rust.Nilas.Funs.Suite
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::list::put_number]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.put_number_loop.body
  (x : Std.U64) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 8#u32 * i
    let i2 ← x >>> i1
    let i3 ← lift (UScalar.cast .U8 i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [nilas::list::put_number]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.put_number_loop
  (iter : core.ops.range.Range Std.U32) (out : alloc.vec.Vec Std.U8)
  (x : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.put_number_loop.body x iter1 out1)
    (iter, out)

/-- [nilas::list::put_number]:
    Source: 'nilas/src/list.rs' -/
@[reducible]
def _root_.nilas.list.put_number
  (out : alloc.vec.Vec Std.U8) (x : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  list.put_number_loop { start := 0#u32, «end» := 8#u32 } out x

/-- [nilas::list::number_at]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.number_at_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← 8#usize * i
    let i5 ← i3 <<< i4
    let x1 ← lift (x ||| i5)
    ok (cont (iter1, x1))

/-- [nilas::list::number_at]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.number_at_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => list.number_at_loop.body bytes «at» iter1 x1)
    (iter, x)

/-- [nilas::list::number_at]:
    Source: 'nilas/src/list.rs' -/
@[reducible]
def _root_.nilas.list.number_at
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  list.number_at_loop { start := 0#usize, «end» := 8#usize } bytes «at» 0#u64

/-- [nilas::list::HEAD]
    Source: 'nilas/src/list.rs' -/
@[global_simps, irreducible] def _root_.nilas.list.HEAD : Std.Usize := 11#usize

/-- [nilas::list::{nilas::list::List}::key]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.List.key
  (self : list.List) (party1 : Std.U8) : Result (Slice Std.U8) := do
  if party1 = 0#u8
  then
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.bytes { «end» := 0#usize }
  else
    let i ← lift (UScalar.cast .Usize party1)
    if i > self.n
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        self.bytes { «end» := 0#usize }
    else
      let len ← mldsa.params.Set.pk_len self.set
      let i1 ← lift (UScalar.cast .Usize party1)
      let i2 ← i1 - 1#usize
      let i3 ← len * i2
      let «at» ← list.HEAD + i3
      let i4 ← «at» + len
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.bytes { start := «at», «end» := i4 }

/-- [nilas::list::{nilas::list::List}::rising]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.List.rising_loop.body
  (self : list.List) (parties : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← Slice.index_usize parties j
    let p ← lift (UScalar.cast .Usize i)
    if p <= last
    then ok (cont (iter1, false, p))
    else
      if p > self.n
      then ok (cont (iter1, false, p))
      else ok (cont (iter1, good, p))

/-- [nilas::list::{nilas::list::List}::rising]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.List.rising_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (parties : Slice Std.U8) (good : Bool) (last : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1, last1) => list.List.rising_loop.body self parties iter1
      good1 last1)
    (iter, good, last)

/-- [nilas::list::{nilas::list::List}::rising]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.List.rising
  (self : list.List) (parties : Slice Std.U8) : Result Bool := do
  let i := Slice.len parties
  list.List.rising_loop { start := 0#usize, «end» := i } self parties true
    0#usize

/-- [nilas::list::equal_at]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.equal_at_loop.body
  (bytes : Slice Std.U8) (a : Std.Usize) (b : Std.Usize) (len : Std.Usize)
  (same : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  if same
  then
    if i < len
    then
      let i1 ← a + i
      let i2 ← Slice.index_usize bytes i1
      let i3 ← b + i
      let i4 ← Slice.index_usize bytes i3
      let i5 ← i + 1#usize
      ok (cont (i2 = i4, i5))
    else ok (done true)
  else ok (done false)

/-- [nilas::list::equal_at]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.equal_at_loop
  (bytes : Slice Std.U8) (a : Std.Usize) (b : Std.Usize) (len : Std.Usize)
  (same : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (same1, i1) => list.equal_at_loop.body bytes a b len same1 i1)
    (same, i)

/-- [nilas::list::equal_at]:
    Source: 'nilas/src/list.rs' -/
@[reducible]
def _root_.nilas.list.equal_at
  (bytes : Slice Std.U8) (a : Std.Usize) (b : Std.Usize) (len : Std.Usize) :
  Result Bool
  := do
  list.equal_at_loop bytes a b len true 0#usize

/-- [nilas::list::is_new]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.is_new_loop.body
  (bytes : Slice Std.U8) (i : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (new : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done new)
  | some j =>
    let i1 ← len * i
    let i2 ← list.HEAD + i1
    let i3 ← len * j
    let i4 ← list.HEAD + i3
    let b ← list.equal_at bytes i2 i4 len
    if b
    then ok (cont (iter1, false))
    else ok (cont (iter1, new))

/-- [nilas::list::is_new]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.is_new_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (i : Std.Usize) (len : Std.Usize) (new : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, new1) => list.is_new_loop.body bytes i len iter1 new1)
    (iter, new)

/-- [nilas::list::is_new]:
    Source: 'nilas/src/list.rs' -/
@[reducible]
def _root_.nilas.list.is_new
  (bytes : Slice Std.U8) (i : Std.Usize) (len : Std.Usize) : Result Bool := do
  list.is_new_loop { start := 0#usize, «end» := i } bytes i len true

/-- [nilas::list::{nilas::list::List}::distinct]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.List.distinct_loop.body
  (s : mldsa.params.Set) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s1 := alloc.vec.Vec.deref v
    let i1 ← mldsa.params.Set.pk_len s
    let b ← list.is_new s1 i i1
    if b
    then ok (cont (iter1, good))
    else ok (cont (iter1, false))

/-- [nilas::list::{nilas::list::List}::distinct]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.List.distinct_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.params.Set)
  (v : alloc.vec.Vec Std.U8) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => list.List.distinct_loop.body s v iter1 good1)
    (iter, good)

/-- [nilas::list::{nilas::list::List}::distinct]:
    Source: 'nilas/src/list.rs' -/
@[reducible]
def _root_.nilas.list.List.distinct (self : list.List) : Result Bool := do
  list.List.distinct_loop { start := 0#usize, «end» := self.n } self.set
    self.bytes true

/-- [nilas::list::encodable]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.encodable_loop.body
  (set : mldsa.params.Set) (keys : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let v ← Slice.index_usize keys i
    let i1 := alloc.vec.Vec.len v
    let i2 ← mldsa.params.Set.pk_len set
    if i1 != i2
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [nilas::list::encodable]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.encodable_loop
  (iter : core.ops.range.Range Std.Usize) (set : mldsa.params.Set)
  (keys : Slice (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => list.encodable_loop.body set keys iter1 good1)
    (iter, good)

/-- [nilas::list::encodable]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.encodable
  (set : mldsa.params.Set) (t : Std.Usize)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let good : Bool ←
    if t < 256#usize
    then let i := Slice.len keys
         ok (i < 256#usize)
    else ok false
  let i := Slice.len keys
  list.encodable_loop { start := 0#usize, «end» := i } set keys good

/-- [nilas::list::{nilas::list::List}::encode]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.List.encode_loop0.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize keys i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nilas::list::{nilas::list::List}::encode]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.List.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.encode_loop0.body keys iter1 out1)
    (iter, out)

/-- [nilas::list::{nilas::list::List}::encode]: loop body 1:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.List.encode_loop1.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize keys i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nilas::list::{nilas::list::List}::encode]: loop 1:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.List.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.encode_loop1.body keys iter1 out1)
    (iter, out)

/-- [nilas::list::{nilas::list::List}::encode]: loop body 2:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.List.encode_loop2.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize keys i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nilas::list::{nilas::list::List}::encode]: loop 2:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.List.encode_loop2
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.encode_loop2.body keys iter1 out1)
    (iter, out)

/-- [nilas::list::{nilas::list::List}::encode]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.List.encode
  (set : mldsa.params.Set) (t : Std.Usize) (not_after : Std.U64)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← list.encodable set t keys
  if b
  then
    match set with
    | mldsa.params.Set.MlDsa44 =>
      let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 44#u8
      let i ← lift (UScalar.cast .U8 t)
      let out1 ← alloc.vec.Vec.push out i
      let i1 := Slice.len keys
      let i2 ← lift (UScalar.cast .U8 i1)
      let out2 ← alloc.vec.Vec.push out1 i2
      let out3 ← list.put_number out2 not_after
      let i3 := Slice.len keys
      list.List.encode_loop0 { start := 0#usize, «end» := i3 } keys out3
    | mldsa.params.Set.MlDsa65 =>
      let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 65#u8
      let i ← lift (UScalar.cast .U8 t)
      let out1 ← alloc.vec.Vec.push out i
      let i1 := Slice.len keys
      let i2 ← lift (UScalar.cast .U8 i1)
      let out2 ← alloc.vec.Vec.push out1 i2
      let out3 ← list.put_number out2 not_after
      let i3 := Slice.len keys
      list.List.encode_loop1 { start := 0#usize, «end» := i3 } keys out3
    | mldsa.params.Set.MlDsa87 =>
      let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 87#u8
      let i ← lift (UScalar.cast .U8 t)
      let out1 ← alloc.vec.Vec.push out i
      let i1 := Slice.len keys
      let i2 ← lift (UScalar.cast .U8 i1)
      let out2 ← alloc.vec.Vec.push out1 i2
      let out3 ← list.put_number out2 not_after
      let i3 := Slice.len keys
      list.List.encode_loop2 { start := 0#usize, «end» := i3 } keys out3
  else ok (alloc.vec.Vec.new Std.U8)

/-- [nilas::list::{nilas::list::List}::decode_under]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.List.decode_under
  (label : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (core.result.Result list.List Abort)
  := do
  let i := Slice.len bytes
  if i < list.HEAD
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize bytes 0#usize
    match i1 with
    | 65#uscalar =>
      let i2 ← Slice.index_usize bytes 1#usize
      let t ← lift (UScalar.cast .Usize i2)
      let i3 ← Slice.index_usize bytes 2#usize
      let n ← lift (UScalar.cast .Usize i3)
      let len ← mldsa.params.Set.pk_len mldsa.params.Set.MlDsa65
      if t < 2#usize
      then ok (core.result.Result.Err Abort.Malformed)
      else
        if n < t
        then ok (core.result.Result.Err Abort.Malformed)
        else
          if n > 128#usize
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let i4 := Slice.len bytes
            let i5 ← n * len
            let i6 ← list.HEAD + i5
            if i4 != i6
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let v ← hash.g label bytes 64#usize
              let s := alloc.vec.Vec.deref v
              let hash1 ← commit.digest_from s 0#usize
              let i7 ← list.number_at bytes 3#usize
              let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
              ok (core.result.Result.Ok
                {
                  set := mldsa.params.Set.MlDsa65,
                  t,
                  n,
                  not_after := i7,
                  hash := hash1,
                  bytes := v1
                })
    | 87#uscalar =>
      let i2 ← Slice.index_usize bytes 1#usize
      let t ← lift (UScalar.cast .Usize i2)
      let i3 ← Slice.index_usize bytes 2#usize
      let n ← lift (UScalar.cast .Usize i3)
      let len ← mldsa.params.Set.pk_len mldsa.params.Set.MlDsa87
      if t < 2#usize
      then ok (core.result.Result.Err Abort.Malformed)
      else
        if n < t
        then ok (core.result.Result.Err Abort.Malformed)
        else
          if n > 128#usize
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let i4 := Slice.len bytes
            let i5 ← n * len
            let i6 ← list.HEAD + i5
            if i4 != i6
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let v ← hash.g label bytes 64#usize
              let s := alloc.vec.Vec.deref v
              let hash1 ← commit.digest_from s 0#usize
              let i7 ← list.number_at bytes 3#usize
              let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
              ok (core.result.Result.Ok
                {
                  set := mldsa.params.Set.MlDsa87,
                  t,
                  n,
                  not_after := i7,
                  hash := hash1,
                  bytes := v1
                })
    | _ => ok (core.result.Result.Err Abort.Malformed)

/-- [nilas::list::{nilas::list::List}::decode]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.List.decode
  (bytes : Slice Std.U8) : Result (core.result.Result list.List Abort) := do
  let s ← lift (Array.to_slice suite.LIST)
  list.List.decode_under s bytes

/-- [nilas::list::place_of]: loop body 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop_body]
def _root_.nilas.list.place_of_loop.body
  (parties : Slice Std.U8) (party1 : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (place : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some j =>
    let i ← Slice.index_usize parties j
    if i = party1
    then ok (cont (iter1, o))
    else ok (cont (iter1, place))

/-- [nilas::list::place_of]: loop 0:
    Source: 'nilas/src/list.rs' -/
@[rust_loop]
def _root_.nilas.list.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (party1 : Std.U8) (place : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, place1) => list.place_of_loop.body parties party1 iter1
      place1)
    (iter, place)

/-- [nilas::list::place_of]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.place_of
  (parties : Slice Std.U8) (party1 : Std.U8) : Result (Option Std.Usize) := do
  let i := Slice.len parties
  list.place_of_loop { start := 0#usize, «end» := i } parties party1 none

/-- [nilas::list::{nilas::list::Basis}::under]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.Basis.under
  (label : Slice Std.U8) (domain : Slice Std.U8) : Result list.Basis := do
  let v ← hash.g label domain 32#usize
  let s := alloc.vec.Vec.deref v
  let rho ← commit.salt_from s 0#usize
  let a ← hash.matrix rho
  let column ← challenge.first_column a
  ok { rho, a, column }

/-- [nilas::list::{nilas::list::Group}::from_list]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.Group.from_list
  (list1 : list.List) (domain : Array Std.U8 32#usize) :
  Result list.Group
  := do
  let row ← params.row list1.t
  let s ← lift (Array.to_slice suite.RHO)
  let s1 ← lift (Array.to_slice domain)
  let b ← list.Basis.under s s1
  ok { list := list1, row, basis := b }

/-- [nilas::list::{nilas::list::Group}::new]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.Group.new
  (list1 : Slice Std.U8) (domain : Array Std.U8 32#usize) :
  Result (core.result.Result list.Group Abort)
  := do
  let r ← list.List.decode list1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← list.List.distinct val
    if b
    then let g ← list.Group.from_list val domain
         ok (core.result.Result.Ok g)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      list.Group (core.convert.FromSame Abort) residual

/-- [nilas::list::{nilas::list::Group}::of]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.Group.of
  (list1 : Slice Std.U8) (domain : Array Std.U8 32#usize) :
  Result (core.result.Result list.Group Abort)
  := do
  let r ← list.List.decode list1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← list.Group.from_list val domain
    ok (core.result.Result.Ok g)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      list.Group (core.convert.FromSame Abort) residual

/-- [nilas::list::{nilas::list::Group}::list]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.Group.impl.list (self : list.Group) : Result list.List := do
  ok self.list

/-- [nilas::list::{nilas::list::Group}::row]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.Group.impl.row (self : list.Group) : Result params.Row := do
  ok self.row

/-- [nilas::list::{nilas::list::Group}::basis]:
    Source: 'nilas/src/list.rs' -/
def _root_.nilas.list.Group.impl.basis (self : list.Group) : Result list.Basis := do
  ok self.basis

end nilas
