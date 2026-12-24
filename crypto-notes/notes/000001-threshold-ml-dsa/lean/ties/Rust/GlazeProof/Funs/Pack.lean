-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::new]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.new (b : Slice Std.U8) : Result pack.Reader := do
  ok { b, «at» := 0#usize, ok := true }

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::bits]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Reader.bits_loop.body
  (s : Slice Std.U8) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i1 =>
    let p ← i + i1
    let i2 ← p / 8#usize
    let i3 ← Slice.index_usize s i2
    let i4 ← p % 8#usize
    let i5 ← i3 >>> i4
    let bit ← lift (i5 &&& 1#u8)
    let i6 ← lift (UScalar.cast .U64 bit)
    let i7 ← i6 <<< i1
    let v1 ← lift (v ||| i7)
    ok (cont (iter1, v1))

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::bits]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Reader.bits_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U8) (i : Std.Usize)
  (v : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, v1) => pack.Reader.bits_loop.body s i iter1 v1)
    (iter, v)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::bits]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.bits
  (self : pack.Reader) (n : Std.U32) : Result (Std.U64 × pack.Reader) := do
  let n1 ← lift (UScalar.cast .Usize n)
  if self.ok
  then
    let i ← self.at + n1
    let i1 := Slice.len self.b
    let i2 ← 8#usize * i1
    if i > i2
    then ok (0#u64, { self with ok := false })
    else
      let v ←
        pack.Reader.bits_loop { start := 0#usize, «end» := n1 } self.b 
          self.at 0#u64
      let i3 ← self.at + n1
      ok (v, { self with «at» := i3 })
  else ok (0#u64, self)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::fp]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.fp (self : pack.Reader) : Result (field.Fp × pack.Reader) := do
  let (v, self1) ← pack.Reader.bits self field.BITS
  let o ← field.Fp.from_canonical v
  match o with
  | none => ok (field.Fp.ZERO, { self1 with ok := false })
  | some x => ok (x, self1)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::fps]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Reader.fps_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (v : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Reader ×
    (alloc.vec.Vec field.Fp)) ((Slice Std.U8) × Std.Usize × Bool ×
    (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, self.ok, v))
  | some _ =>
    let (f, self1) ← pack.Reader.fp self
    let v1 ← alloc.vec.Vec.push v f
    ok (cont (iter1, self1, v1))

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::fps]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Reader.fps_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (v : alloc.vec.Vec field.Fp) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, self1, v1) => pack.Reader.fps_loop.body iter1 self1 v1)
    (iter, self, v)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::fps]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.fps
  (self : pack.Reader) (n : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × pack.Reader)
  := do
  let i ← 1#usize <<< 16#i32
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i
  let v := alloc.vec.Vec.with_capacity field.Fp i1
  let (s, i2, b, v1) ←
    pack.Reader.fps_loop { start := 0#usize, «end» := n } self v
  ok (v1, { b := s, «at» := i2, ok := b })

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::rows]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Reader.rows_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ((Slice Std.U8) × Std.Usize ×
    Bool × (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, self.ok, v))
  | some _ =>
    let (v1, self1) ← pack.Reader.fps self n
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, self1, v2))

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::rows]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Reader.rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader) (n : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec (alloc.vec.Vec
    field.Fp)))
  := do
  loop
    (fun (iter1, self1, v1) => pack.Reader.rows_loop.body n iter1 self1 v1)
    (iter, self, v)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::rows]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.rows
  (self : pack.Reader) (rows : Std.Usize) (n : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × pack.Reader)
  := do
  let i ← 1#usize <<< 16#i32
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize rows i
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i1
  let (s, i2, b, v1) ←
    pack.Reader.rows_loop { start := 0#usize, «end» := rows } self n v
  ok (v1, { b := s, «at» := i2, ok := b })

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::bytes]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Reader.bytes_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Reader ×
    (alloc.vec.Vec Std.U8)) ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, self.ok, v))
  | some _ =>
    let (i, self1) ← pack.Reader.bits self 8#u32
    let i1 ← lift (UScalar.cast .U8 i)
    let v1 ← alloc.vec.Vec.push v i1
    ok (cont (iter1, self1, v1))

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::bytes]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Reader.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (v : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, v1) => pack.Reader.bytes_loop.body iter1 self1 v1)
    (iter, self, v)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::bytes]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.bytes
  (self : pack.Reader) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × pack.Reader)
  := do
  let i ← 1#usize <<< 16#i32
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let (s, i2, b, v1) ←
    pack.Reader.bytes_loop { start := 0#usize, «end» := n } self v
  ok (v1, { b := s, «at» := i2, ok := b })

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::digest]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Reader.digest_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (d : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Reader × (Array
    Std.U8 64#usize)) ((Slice Std.U8) × Std.Usize × Bool × (Array Std.U8
    64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, self.ok, d))
  | some i =>
    let (i1, self1) ← pack.Reader.bits self 8#u32
    let i2 ← lift (UScalar.cast .U8 i1)
    let a ← Array.update d i i2
    ok (cont (iter1, self1, a))

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::digest]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Reader.digest_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (d : Array Std.U8 64#usize) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, self1, d1) => pack.Reader.digest_loop.body iter1 self1 d1)
    (iter, self, d)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::digest]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.digest
  (self : pack.Reader) (out : Std.Usize) :
  Result ((Array Std.U8 64#usize) × pack.Reader)
  := do
  let d := Array.repeat 64#usize 0#u8
  let (s, i, b, d1) ←
    pack.Reader.digest_loop { start := 0#usize, «end» := out } self d
  ok (d1, { b := s, «at» := i, ok := b })

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::digests]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Reader.digests_loop.body
  (out : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : pack.Reader) (v : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Reader ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((Slice Std.U8) × Std.Usize × Bool
    × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, self.ok, v))
  | some _ =>
    let (a, self1) ← pack.Reader.digest self out
    let v1 ← alloc.vec.Vec.push v a
    ok (cont (iter1, self1, v1))

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::digests]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Reader.digests_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Reader)
  (out : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  loop
    (fun (iter1, self1, v1) => pack.Reader.digests_loop.body out iter1 self1
      v1)
    (iter, self, v)

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::digests]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.digests
  (self : pack.Reader) (n : Std.Usize) (out : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × pack.Reader)
  := do
  let i ← 1#usize <<< 16#i32
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i1
  let (s, i2, b, v1) ←
    pack.Reader.digests_loop { start := 0#usize, «end» := n } self out v
  ok (v1, { b := s, «at» := i2, ok := b })

/-- [glaze_proof::pack::{glaze_proof::pack::Reader<'a>}::end]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Reader.end (self : pack.Reader) : Result (Bool × pack.Reader) := do
  if self.ok
  then
    let i ← core.num.Usize.div_ceil self.at 8#usize
    let i1 := Slice.len self.b
    if i != i1
    then ok (false, self)
    else
      let i2 := Slice.len self.b
      let i3 ← 8#usize * i2
      let rest ← i3 - self.at
      let rest1 ← lift (UScalar.cast .U32 rest)
      let (i4, self1) ← pack.Reader.bits self rest1
      if i4 = 0#u64
      then ok (self1.ok, self1)
      else ok (false, self1)
  else ok (false, self)

end glaze_proof
