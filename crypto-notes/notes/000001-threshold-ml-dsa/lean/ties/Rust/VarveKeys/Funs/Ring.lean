-- Written by code/translate.sh from the crate varve-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.VarveKeys.Types
import Rust.VarveKeys.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_keys

variable [X : Ext]

/-- [varve_keys::ring::VECTOR]
    Source: 'varve-keys/src/ring.rs' -/
@[global_simps, irreducible] def _root_.varve_keys.ring.VECTOR : Std.Usize := 1024#usize

/-- [varve_keys::ring::add_product]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.add_product_loop.body
  (a : Slice Std.U16) (b : Slice Std.U16) (zetas : Array Std.U16 128#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize zetas i
    let i2 ← Array.index_usize zetas i
    let i3 ← varve.field.mul i1 i2
    let gamma ← varve.field.mul 17#u16 i3
    let i4 ← 2#usize * i
    let a0 ← Slice.index_usize a i4
    let i5 ← 2#usize * i
    let i6 ← i5 + 1#usize
    let a1 ← Slice.index_usize a i6
    let i7 ← 2#usize * i
    let b0 ← Slice.index_usize b i7
    let i8 ← 2#usize * i
    let i9 ← i8 + 1#usize
    let b1 ← Slice.index_usize b i9
    let i10 ← varve.field.mul a0 b0
    let i11 ← varve.field.mul a1 b1
    let i12 ← varve.field.mul i11 gamma
    let even ← varve.field.add i10 i12
    let i13 ← varve.field.mul a0 b1
    let i14 ← varve.field.mul a1 b0
    let odd ← varve.field.add i13 i14
    let i15 ← 2#usize * i
    let old_even ← Slice.index_usize sum i15
    let i16 ← 2#usize * i
    let i17 ← i16 + 1#usize
    let old_odd ← Slice.index_usize sum i17
    let i18 ← varve.field.add old_even even
    let i19 ← 2#usize * i
    let sum1 ← Slice.update sum i19 i18
    let i20 ← varve.field.add old_odd odd
    let i21 ← 2#usize * i
    let i22 ← i21 + 1#usize
    let s ← Slice.update sum1 i22 i20
    ok (cont (iter1, s))

/-- [varve_keys::ring::add_product]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U16)
  (a : Slice Std.U16) (b : Slice Std.U16) (zetas : Array Std.U16 128#usize) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, sum1) => ring.add_product_loop.body a b zetas iter1 sum1)
    (iter, sum)

/-- [varve_keys::ring::add_product]:
    Source: 'varve-keys/src/ring.rs' -/
@[reducible]
def _root_.varve_keys.ring.add_product
  (sum : Slice Std.U16) (a : Slice Std.U16) (b : Slice Std.U16)
  (zetas : Array Std.U16 128#usize) :
  Result (Slice Std.U16)
  := do
  ring.add_product_loop { start := 0#usize, «end» := 128#usize } sum a b zetas

/-- [varve_keys::ring::reversed]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.reversed_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some bit =>
    let i1 ← i >>> bit
    let i2 ← lift (i1 &&& 1#usize)
    let i3 ← 6#usize - bit
    let i4 ← i2 <<< i3
    let out1 ← lift (out ||| i4)
    ok (cont (iter1, out1))

/-- [varve_keys::ring::reversed]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.reversed_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => ring.reversed_loop.body i iter1 out1)
    (iter, out)

/-- [varve_keys::ring::reversed]:
    Source: 'varve-keys/src/ring.rs' -/
@[reducible]
def _root_.varve_keys.ring.reversed (i : Std.Usize) : Result Std.Usize := do
  ring.reversed_loop { start := 0#usize, «end» := 7#usize } i 0#usize

/-- [varve_keys::ring::zetas]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.zetas_loop0.body
  (iter : core.ops.range.Range Std.Usize) (powers : Array Std.U16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    128#usize)) (Array Std.U16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize powers i1
    let i3 ← varve.field.mul i2 17#u16
    let a ← Array.update powers i i3
    ok (cont (iter1, a))

/-- [varve_keys::ring::zetas]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.zetas_loop0
  (iter : core.ops.range.Range Std.Usize) (powers : Array Std.U16 128#usize) :
  Result (Array Std.U16 128#usize)
  := do
  loop
    (fun (iter1, powers1) => ring.zetas_loop0.body iter1 powers1)
    (iter, powers)

/-- [varve_keys::ring::zetas]: loop body 1:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.zetas_loop1.body
  (powers : Array Std.U16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    128#usize)) (Array Std.U16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← ring.reversed i
    let i2 ← Array.index_usize powers i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [varve_keys::ring::zetas]: loop 1:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.zetas_loop1
  (iter : core.ops.range.Range Std.Usize) (powers : Array Std.U16 128#usize)
  (out : Array Std.U16 128#usize) :
  Result (Array Std.U16 128#usize)
  := do
  loop
    (fun (iter1, out1) => ring.zetas_loop1.body powers iter1 out1)
    (iter, out)

/-- [varve_keys::ring::zetas]:
    Source: 'varve-keys/src/ring.rs' -/
def _root_.varve_keys.ring.zetas : Result (Array Std.U16 128#usize) := do
  let powers := Array.repeat 128#usize 1#u16
  let powers1 ←
    ring.zetas_loop0 { start := 1#usize, «end» := 128#usize } powers
  let out := Array.repeat 128#usize 0#u16
  ring.zetas_loop1 { start := 0#usize, «end» := 128#usize } powers1 out

/-- [varve_keys::ring::matrix_times]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.matrix_times_loop.body
  (rho : Slice Std.U8) (v : Slice Std.U16) (zetas : Array Std.U16 128#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some place =>
    let i ← place / 4#usize
    let j ← place % 4#usize
    let entry ← hash.matrix_entry rho i j
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) out { start := i1, «end» := i3 }
    let s1 := alloc.vec.Vec.deref entry
    let i4 ← 256#usize * j
    let i5 ← j + 1#usize
    let i6 ← 256#usize * i5
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) v { start := i4, «end» := i6 }
    let s3 ← ring.add_product s s1 s2 zetas
    let out1 := index_mut_back s3
    ok (cont (iter1, out1))

/-- [varve_keys::ring::matrix_times]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.matrix_times_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Slice Std.U8)
  (v : Slice Std.U16) (zetas : Array Std.U16 128#usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => ring.matrix_times_loop.body rho v zetas iter1 out1)
    (iter, out)

/-- [varve_keys::ring::matrix_times]:
    Source: 'varve-keys/src/ring.rs' -/
def _root_.varve_keys.ring.matrix_times
  (rho : Slice Std.U8) (v : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let zetas ← ring.zetas
  let out ← alloc.vec.from_elem core.clone.CloneU16 0#u16 ring.VECTOR
  ring.matrix_times_loop { start := 0#usize, «end» := 16#usize } rho v zetas
    out

/-- [varve_keys::ring::forward]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.forward_loop.body
  (zetas : Array Std.U16 128#usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (f : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some j =>
    let block ← j / len
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← j % len
    let «at» ← i1 + i2
    let i3 ← 128#usize / len
    let i4 ← i3 + block
    let i5 ← Array.index_usize zetas i4
    let i6 ← «at» + len
    let i7 ← Slice.index_usize f i6
    let t ← varve.field.mul i5 i7
    let low ← Slice.index_usize f «at»
    let i8 ← varve.field.sub low t
    let i9 ← «at» + len
    let f1 ← Slice.update f i9 i8
    let i10 ← varve.field.add low t
    let s ← Slice.update f1 «at» i10
    ok (cont (iter1, s))

/-- [varve_keys::ring::forward]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.forward_loop
  (iter : core.ops.range.Range Std.Usize) (f : Slice Std.U16)
  (zetas : Array Std.U16 128#usize) (len : Std.Usize) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, f1) => ring.forward_loop.body zetas len iter1 f1)
    (iter, f)

/-- [varve_keys::ring::forward]:
    Source: 'varve-keys/src/ring.rs' -/
@[reducible]
def _root_.varve_keys.ring.forward
  (f : Slice Std.U16) (zetas : Array Std.U16 128#usize) (len : Std.Usize) :
  Result (Slice Std.U16)
  := do
  ring.forward_loop { start := 0#usize, «end» := 128#usize } f zetas len

/-- [varve_keys::ring::ntt]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.ntt_loop.body
  (zetas : Array Std.U16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some step =>
    let i ← step / 7#usize
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16) v
        { start := i1, «end» := i3 }
    let i4 ← step % 7#usize
    let i5 ← 128#usize >>> i4
    let s1 ← ring.forward s zetas i5
    let v1 := index_mut_back s1
    ok (cont (iter1, v1))

/-- [varve_keys::ring::ntt]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.ntt_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U16)
  (zetas : Array Std.U16 128#usize) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, v1) => ring.ntt_loop.body zetas iter1 v1)
    (iter, v)

/-- [varve_keys::ring::ntt]:
    Source: 'varve-keys/src/ring.rs' -/
def _root_.varve_keys.ring.ntt (v : Slice Std.U16) : Result (Slice Std.U16) := do
  let zetas ← ring.zetas
  let i := Slice.len v
  let i1 ← i / 256#usize
  let i2 ← 7#usize * i1
  ring.ntt_loop { start := 0#usize, «end» := i2 } v zetas

/-- [varve_keys::ring::backward]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.backward_loop.body
  (zetas : Array Std.U16 128#usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (f : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some j =>
    let block ← j / len
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← j % len
    let «at» ← i1 + i2
    let low ← Slice.index_usize f «at»
    let i3 ← «at» + len
    let high ← Slice.index_usize f i3
    let i4 ← varve.field.add low high
    let f1 ← Slice.update f «at» i4
    let i5 ← 256#usize / len
    let i6 ← i5 - 1#usize
    let i7 ← i6 - block
    let i8 ← Array.index_usize zetas i7
    let i9 ← varve.field.sub high low
    let i10 ← varve.field.mul i8 i9
    let i11 ← «at» + len
    let s ← Slice.update f1 i11 i10
    ok (cont (iter1, s))

/-- [varve_keys::ring::backward]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.backward_loop
  (iter : core.ops.range.Range Std.Usize) (f : Slice Std.U16)
  (zetas : Array Std.U16 128#usize) (len : Std.Usize) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, f1) => ring.backward_loop.body zetas len iter1 f1)
    (iter, f)

/-- [varve_keys::ring::backward]:
    Source: 'varve-keys/src/ring.rs' -/
@[reducible]
def _root_.varve_keys.ring.backward
  (f : Slice Std.U16) (zetas : Array Std.U16 128#usize) (len : Std.Usize) :
  Result (Slice Std.U16)
  := do
  ring.backward_loop { start := 0#usize, «end» := 128#usize } f zetas len

/-- [varve_keys::ring::inverse_ntt]: loop body 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.inverse_ntt_loop0.body
  (zetas : Array Std.U16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some step =>
    let i ← step / 7#usize
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16) v
        { start := i1, «end» := i3 }
    let i4 ← step % 7#usize
    let i5 ← 2#usize <<< i4
    let s1 ← ring.backward s zetas i5
    let v1 := index_mut_back s1
    ok (cont (iter1, v1))

/-- [varve_keys::ring::inverse_ntt]: loop 0:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.inverse_ntt_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U16)
  (zetas : Array Std.U16 128#usize) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, v1) => ring.inverse_ntt_loop0.body zetas iter1 v1)
    (iter, v)

/-- [varve_keys::ring::inverse_ntt]: loop body 1:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop_body]
def _root_.varve_keys.ring.inverse_ntt_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i ← Slice.index_usize v j
    let i1 ← varve.field.mul i 3303#u16
    let s ← Slice.update v j i1
    ok (cont (iter1, s))

/-- [varve_keys::ring::inverse_ntt]: loop 1:
    Source: 'varve-keys/src/ring.rs' -/
@[rust_loop]
def _root_.varve_keys.ring.inverse_ntt_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, v1) => ring.inverse_ntt_loop1.body iter1 v1)
    (iter, v)

/-- [varve_keys::ring::inverse_ntt]:
    Source: 'varve-keys/src/ring.rs' -/
def _root_.varve_keys.ring.inverse_ntt (v : Slice Std.U16) : Result (Slice Std.U16) := do
  let zetas ← ring.zetas
  let i := Slice.len v
  let i1 ← i / 256#usize
  let i2 ← 7#usize * i1
  let v1 ← ring.inverse_ntt_loop0 { start := 0#usize, «end» := i2 } v zetas
  let i3 := Slice.len v1
  ring.inverse_ntt_loop1 { start := 0#usize, «end» := i3 } v1

end varve_keys
