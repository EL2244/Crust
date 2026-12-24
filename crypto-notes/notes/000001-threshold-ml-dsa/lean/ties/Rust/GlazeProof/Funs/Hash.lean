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

/-- [glaze_proof::hash::{glaze_proof::hash::Hasher}::new]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Hasher.new
  (label : Slice Std.U8) (out : Std.Usize) : Result hash.Hasher := do
  let x ← mldsa.keccak.Xof.labelled label
  ok { base := x, out }

/-- [glaze_proof::hash::{glaze_proof::hash::Hasher}::with_context]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Hasher.with_context
  (label : Slice Std.U8) (context : Slice Std.U8) (out : Std.Usize) :
  Result hash.Hasher
  := do
  let base ← mldsa.keccak.Xof.labelled label
  let base1 ← mldsa.keccak.Xof.absorb_string base context
  ok { base := base1, out }

/-- [glaze_proof::hash::{glaze_proof::hash::Hasher}::start]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Hasher.start (self : hash.Hasher) : Result mldsa.keccak.Xof := do
  mldsa.keccak.Xof.Insts.CoreCloneClone.clone self.base

/-- [glaze_proof::hash::{glaze_proof::hash::Hasher}::end]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Hasher.end
  (self : hash.Hasher) (x : mldsa.keccak.Xof) :
  Result (Array Std.U8 64#usize)
  := do
  let d := Array.repeat 64#usize 0#u8
  let s ← mldsa.keccak.Xof.finish x
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) d
      { «end» := self.out }
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (index_mut_back s2)

/-- [glaze_proof::hash::{glaze_proof::hash::Hasher}::node]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Hasher.node
  (self : hash.Hasher) (left : Array Std.U8 64#usize)
  (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← hash.Hasher.start self
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) left
      { «end» := self.out }
  let x1 ← mldsa.keccak.Xof.absorb x s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) right
      { «end» := self.out }
  let x2 ← mldsa.keccak.Xof.absorb x1 s1
  hash.Hasher.end self x2

/-- [glaze_proof::hash::absorb_elements]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.absorb_elements_loop.body
  (v : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let f ← Slice.index_usize v i
    let a ← field.Fp.to_bytes f
    let s ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [glaze_proof::hash::absorb_elements]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.absorb_elements_loop
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (v : Slice field.Fp) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => hash.absorb_elements_loop.body v iter1 x1)
    (iter, x)

/-- [glaze_proof::hash::absorb_elements]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.absorb_elements
  (x : mldsa.keccak.Xof) (v : Slice field.Fp) : Result mldsa.keccak.Xof := do
  let i := Slice.len v
  hash.absorb_elements_loop { start := 0#usize, «end» := i } x v

/-- [glaze_proof::hash::{impl core::clone::Clone for glaze_proof::hash::Transcript}::clone]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Transcript.Insts.CoreCloneClone.clone
  (self : hash.Transcript) : Result hash.Transcript := do
  let x ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone self.x
  ok { x }

/-- [glaze_proof::hash::{glaze_proof::hash::Transcript}::new]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Transcript.new (label : Slice Std.U8) : Result hash.Transcript := do
  let x ← mldsa.keccak.Xof.labelled label
  ok { x }

/-- [glaze_proof::hash::{glaze_proof::hash::Transcript}::absorb]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Transcript.absorb
  (self : hash.Transcript) (tag : Slice Std.U8) (data : Slice Std.U8) :
  Result hash.Transcript
  := do
  let x ← mldsa.keccak.Xof.absorb_string self.x tag
  let x1 ← mldsa.keccak.Xof.absorb_string x data
  ok { x := x1 }

/-- [glaze_proof::hash::{glaze_proof::hash::Transcript}::absorb_fps]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Transcript.absorb_fps
  (self : hash.Transcript) (tag : Slice Std.U8) (v : Slice field.Fp) :
  Result hash.Transcript
  := do
  let x ← mldsa.keccak.Xof.absorb_string self.x tag
  let i := Slice.len v
  let i1 ← lift (UScalar.cast .U64 i)
  let x1 ← mldsa.keccak.Xof.absorb_number x i1
  let x2 ← hash.absorb_elements x1 v
  ok { x := x2 }

/-- [glaze_proof::hash::{glaze_proof::hash::Transcript}::absorb_number]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Transcript.absorb_number
  (self : hash.Transcript) (tag : Slice Std.U8) (n : Std.U64) :
  Result hash.Transcript
  := do
  let x ← mldsa.keccak.Xof.absorb_string self.x tag
  let x1 ← mldsa.keccak.Xof.absorb_number x n
  ok { x := x1 }

/-- [glaze_proof::hash::{glaze_proof::hash::Transcript}::stream]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.Transcript.stream
  (self : hash.Transcript) (tag : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone self.x
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        99#u8, 104#u8, 97#u8, 108#u8, 108#u8, 101#u8, 110#u8, 103#u8, 101#u8
        ]))
  let x1 ← mldsa.keccak.Xof.absorb_string x s
  let x2 ← mldsa.keccak.Xof.absorb_string x1 tag
  mldsa.keccak.Xof.finish x2

/-- [glaze_proof::hash::sample_fp]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.sample_fp_loop.body
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow mldsa.keccak.Stream (mldsa.keccak.Stream × Std.U64))
  := do
  let b := Array.repeat 8#usize 0#u8
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b
      { «end» := 6#usize }
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let b1 := index_mut_back s3
  let i ← lift (core.num.U64.from_le_bytes b1)
  let i1 ← 1#u64 <<< field.BITS
  let i2 ← i1 - 1#u64
  let v ← lift (i &&& i2)
  let b2 ← ct.open core.core.marker.CopyBool (v < field.P)
  if b2
  then ok (done (s2, v))
  else ok (cont s2)

/-- [glaze_proof::hash::sample_fp]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.sample_fp_loop
  (s : mldsa.keccak.Stream) : Result (mldsa.keccak.Stream × Std.U64) := do
  loop
    (fun s1 => hash.sample_fp_loop.body s1)
    s

/-- [glaze_proof::hash::sample_fp]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.sample_fp
  (s : mldsa.keccak.Stream) : Result (field.Fp × mldsa.keccak.Stream) := do
  let (s1, v) ← hash.sample_fp_loop s
  let f ← field.Fp.new v
  ok (f, s1)

/-- [glaze_proof::hash::sample_fps]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.sample_fps_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (v : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec field.Fp)) ((alloc.vec.Vec field.Fp) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, s))
  | some _ =>
    let (f, s1) ← hash.sample_fp s
    let v1 ← alloc.vec.Vec.push v f
    ok (cont (iter1, s1, v1))

/-- [glaze_proof::hash::sample_fps]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.sample_fps_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (v : alloc.vec.Vec field.Fp) :
  Result ((alloc.vec.Vec field.Fp) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s1, v1) => hash.sample_fps_loop.body iter1 s1 v1)
    (iter, s, v)

/-- [glaze_proof::hash::sample_fps]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.sample_fps
  (s : mldsa.keccak.Stream) (n : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × mldsa.keccak.Stream)
  := do
  let v := alloc.vec.Vec.with_capacity field.Fp n
  hash.sample_fps_loop { start := 0#usize, «end» := n } s v

/-- [glaze_proof::hash::sample_rows]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.sample_rows_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ((alloc.vec.Vec (alloc.vec.Vec
    field.Fp)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, s))
  | some _ =>
    let (v1, s1) ← hash.sample_fps s n
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, s1, v2))

/-- [glaze_proof::hash::sample_rows]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.sample_rows_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (n : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s1, v1) => hash.sample_rows_loop.body n iter1 s1 v1)
    (iter, s, v)

/-- [glaze_proof::hash::sample_rows]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.sample_rows
  (s : mldsa.keccak.Stream) (rows : Std.Usize) (n : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) rows
  hash.sample_rows_loop { start := 0#usize, «end» := rows } s n v

/-- [glaze_proof::hash::sample_index]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.sample_index
  (s : mldsa.keccak.Stream) (n : Std.Usize) :
  Result (Std.Usize × mldsa.keccak.Stream)
  := do
  let b := Array.repeat 4#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let b1 := to_slice_mut_back s3
  let i ← lift (core.num.U32.from_le_bytes b1)
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← n - 1#usize
  let i3 ← lift (i1 &&& i2)
  ok (i3, s2)

/-- [glaze_proof::hash::rising]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.rising_loop.body
  (positions : Slice Std.Usize) (log_n : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Slice.index_usize positions i
    let i2 ← i1 >>> log_n
    let (iter2, b) ←
      if i2 = 0#usize
      then
        do
        let b1 : Bool ←
          if i = 0#usize
          then ok true
          else
            do
            let i3 ← Slice.index_usize positions i
            let i4 ← i - 1#usize
            let i5 ← Slice.index_usize positions i4
            ok (i3 > i5)
        ok (iter1, b1)
      else ok (iter1, false)
    ok (cont (iter2, ok1 && b))

/-- [glaze_proof::hash::rising]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.rising_loop
  (iter : core.ops.range.Range Std.Usize) (positions : Slice Std.Usize)
  (log_n : Std.U32) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => hash.rising_loop.body positions log_n iter1 ok2)
    (iter, ok1)

/-- [glaze_proof::hash::rising]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.rising
  (positions : Slice Std.Usize) (log_n : Std.U32) : Result Bool := do
  let i := Slice.len positions
  hash.rising_loop { start := 0#usize, «end» := i } positions log_n true

/-- [glaze_proof::hash::siblings]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.siblings
  (places : Slice Std.Usize) (i : Std.Usize) : Result Bool := do
  let i1 ← Slice.index_usize places i
  let b ← core.num.Usize.is_multiple_of i1 2#usize
  if b
  then
    let i2 ← i + 1#usize
    let i3 := Slice.len places
    if i2 < i3
    then
      let i4 ← i + 1#usize
      let i5 ← Slice.index_usize places i4
      let i6 ← Slice.index_usize places i
      let i7 ← i6 + 1#usize
      ok (i5 = i7)
    else ok false
  else ok false

/-- [glaze_proof::hash::parents]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.parents_loop.body
  (places : Slice Std.Usize) (next : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (alloc.vec.Vec
    Std.Usize))
  := do
  let i1 := Slice.len places
  if i < i1
  then
    let i2 ← Slice.index_usize places i
    let i3 ← i2 >>> 1#i32
    let next1 ← alloc.vec.Vec.push next i3
    let b ← hash.siblings places i
    let i4 ← if b
             then ok 2#usize
             else ok 1#usize
    let i5 ← i + i4
    ok (cont (next1, i5))
  else ok (done next)

/-- [glaze_proof::hash::parents]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.parents_loop
  (places : Slice Std.Usize) (next : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (next1, i1) => hash.parents_loop.body places next1 i1)
    (next, i)

/-- [glaze_proof::hash::parents]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.parents
  (places : Slice Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len places
  let next := alloc.vec.Vec.with_capacity Std.Usize i
  hash.parents_loop places next 0#usize

/-- [glaze_proof::hash::joined]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.joined
  (place : Std.Usize) (d : Array Std.U8 64#usize) (s : Array Std.U8 64#usize)
  (h : hash.Hasher) :
  Result (Array Std.U8 64#usize)
  := do
  let b ← core.num.Usize.is_multiple_of place 2#usize
  if b
  then hash.Hasher.node h d s
  else hash.Hasher.node h s d

/-- [glaze_proof::hash::climb]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.climb_loop.body
  (places : Slice Std.Usize) (known : Slice (Array Std.U8 64#usize))
  (nodes : Slice (Array Std.U8 64#usize)) (h : hash.Hasher)
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) (taken : Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize ×
    Std.Usize) ((alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize))
  := do
  let i1 := Slice.len places
  if i < i1
  then
    let b ← hash.siblings places i
    if b
    then
      let a ← Slice.index_usize known i
      let i2 ← i + 1#usize
      let a1 ← Slice.index_usize known i2
      let a2 ← hash.Hasher.node h a a1
      let next1 ← alloc.vec.Vec.push next a2
      let i3 ← i + 2#usize
      ok (cont (next1, taken, i3))
    else
      let i2 := Slice.len nodes
      let s ←
        if taken < i2
        then Slice.index_usize nodes taken
        else ok (Array.repeat 64#usize 0#u8)
      let i3 ← Slice.index_usize places i
      let a ← Slice.index_usize known i
      let a1 ← hash.joined i3 a s h
      let next1 ← alloc.vec.Vec.push next a1
      let taken1 ← taken + 1#usize
      let i4 ← i + 1#usize
      ok (cont (next1, taken1, i4))
  else ok (done (next, taken))

/-- [glaze_proof::hash::climb]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.climb_loop
  (places : Slice Std.Usize) (known : Slice (Array Std.U8 64#usize))
  (nodes : Slice (Array Std.U8 64#usize)) (h : hash.Hasher)
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) (taken : Std.Usize)
  (i : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize)
  := do
  loop
    (fun (next1, taken1, i1) => hash.climb_loop.body places known nodes h next1
      taken1 i1)
    (next, taken, i)

/-- [glaze_proof::hash::climb]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.climb
  (places : Slice Std.Usize) (known : Slice (Array Std.U8 64#usize))
  (nodes : Slice (Array Std.U8 64#usize)) («from» : Std.Usize)
  (h : hash.Hasher) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize)
  := do
  let i := Slice.len places
  let next := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  hash.climb_loop places known nodes h next «from» 0#usize

/-- [glaze_proof::hash::root_from]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.root_from_loop.body
  (nodes : Slice (Array Std.U8 64#usize)) (h : hash.Hasher)
  (iter : core.ops.range.Range Std.U32) (places : alloc.vec.Vec Std.Usize)
  (known : alloc.vec.Vec (Array Std.U8 64#usize)) (taken : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize)
    ((alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (known, taken))
  | some _ =>
    let s := alloc.vec.Vec.deref places
    let s1 := alloc.vec.Vec.deref known
    let (known1, taken1) ← hash.climb s s1 nodes taken h
    let s2 := alloc.vec.Vec.deref places
    let places1 ← hash.parents s2
    ok (cont (iter1, places1, known1, taken1))

/-- [glaze_proof::hash::root_from]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.root_from_loop
  (iter : core.ops.range.Range Std.U32) (nodes : Slice (Array Std.U8 64#usize))
  (h : hash.Hasher) (places : alloc.vec.Vec Std.Usize)
  (known : alloc.vec.Vec (Array Std.U8 64#usize)) (taken : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, places1, known1, taken1) => hash.root_from_loop.body nodes h
      iter1 places1 known1 taken1)
    (iter, places, known, taken)

/-- [glaze_proof::hash::root_from]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.root_from
  (positions : Slice Std.Usize) (leaves : Slice (Array Std.U8 64#usize))
  (nodes : Slice (Array Std.U8 64#usize)) (log_n : Std.U32) (h : hash.Hasher) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let b ← core.slice.Slice.is_empty positions
  if b
  then ok none
  else
    let i := Slice.len positions
    let i1 := Slice.len leaves
    if i != i1
    then ok none
    else
      let b1 ← hash.rising positions log_n
      if b1
      then
        let places ← alloc.slice.Slice.to_vec core.clone.CloneUsize positions
        let known ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
            core.clone.CloneU8) leaves
        let (known1, taken) ←
          hash.root_from_loop { start := 0#u32, «end» := log_n } nodes h places
            known 0#usize
        let i2 := Slice.len nodes
        if taken != i2
        then ok none
        else
          let i3 := alloc.vec.Vec.len known1
          if i3 != 1#usize
          then ok none
          else
            let a ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 64#usize)) known1 0#usize
            ok (some a)
      else ok none

/-- [glaze_proof::hash::alone]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.alone_loop.body
  (places : Slice Std.Usize) (count : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i1 := Slice.len places
  if i < i1
  then
    let b ← hash.siblings places i
    if b
    then let i2 ← i + 2#usize
         ok (cont (count, i2))
    else
      let count1 ← count + 1#usize
      let i2 ← i + 1#usize
      ok (cont (count1, i2))
  else ok (done count)

/-- [glaze_proof::hash::alone]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.alone_loop
  (places : Slice Std.Usize) (count : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (count1, i1) => hash.alone_loop.body places count1 i1)
    (count, i)

/-- [glaze_proof::hash::alone]:
    Source: 'glaze/proof/src/hash.rs' -/
@[reducible]
def _root_.glaze_proof.hash.alone (places : Slice Std.Usize) : Result Std.Usize := do
  hash.alone_loop places 0#usize 0#usize

/-- [glaze_proof::hash::nodes_needed]: loop body 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.hash.nodes_needed_loop.body
  (iter : core.ops.range.Range Std.U32) (places : alloc.vec.Vec Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done count)
  | some _ =>
    let s := alloc.vec.Vec.deref places
    let i ← hash.alone s
    let count1 ← count + i
    let s1 := alloc.vec.Vec.deref places
    let places1 ← hash.parents s1
    ok (cont (iter1, places1, count1))

/-- [glaze_proof::hash::nodes_needed]: loop 0:
    Source: 'glaze/proof/src/hash.rs' -/
@[rust_loop]
def _root_.glaze_proof.hash.nodes_needed_loop
  (iter : core.ops.range.Range Std.U32) (places : alloc.vec.Vec Std.Usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, places1, count1) => hash.nodes_needed_loop.body iter1 places1
      count1)
    (iter, places, count)

/-- [glaze_proof::hash::nodes_needed]:
    Source: 'glaze/proof/src/hash.rs' -/
def _root_.glaze_proof.hash.nodes_needed
  (positions : Slice Std.Usize) (log_n : Std.U32) : Result Std.Usize := do
  let places ← alloc.slice.Slice.to_vec core.clone.CloneUsize positions
  hash.nodes_needed_loop { start := 0#u32, «end» := log_n } places 0#usize

end glaze_proof
