-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Describe
import Rust.Ogive.Funs.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Group
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Piece
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Transcript
import Rust.Ogive.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::record::boxed_keys]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.boxed_keys (terms : describe.Terms) : Result Std.Usize := do
  let b ← describe.Terms.seeded terms
  if b
  then ok 0#usize
  else ok (core.convert.num.FromUsizeU16.from terms.n)

/-- [ogive::record::secret_len]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.secret_len
  (terms : describe.Terms) (i : Std.U16) : Result Std.Usize := do
  let i1 ← record.boxed_keys terms
  let s := alloc.vec.Vec.deref terms.blocks
  let v ← sets.without s i
  let i2 := alloc.vec.Vec.len v
  let i3 ← i1 + i2
  32#usize * i3

/-- [ogive::record::read_images]: loop body 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop_body]
def _root_.ogive.record.read_images_loop.body
  («public» : Slice Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool) ((alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (images, fine))
  | some a =>
    let i ← piece.IMAGE
    let i1 ← i * a
    let i2 ← first + i1
    let i3 ← a + 1#usize
    let i4 ← piece.IMAGE
    let i5 ← i4 * i3
    let i6 ← first + i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) «public» { start := i2, «end» := i6 }
    let image ← transcript.unpacked s
    let s1 := alloc.vec.Vec.deref image
    let b ← mldsa.verify.reduced s1 params.K2
    let images1 ← alloc.vec.Vec.push images image
    ok (cont (iter1, images1, fine && b))

/-- [ogive::record::read_images]: loop 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop]
def _root_.ogive.record.read_images_loop
  (iter : core.ops.range.Range Std.Usize) («public» : Slice Std.U8)
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (fine : Bool) (first : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, images1, fine1) => record.read_images_loop.body «public» first
      iter1 images1 fine1)
    (iter, images, fine)

/-- [ogive::record::read_images]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.read_images
  (count : Std.Usize) («public» : Slice Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool)
  := do
  let i := Slice.len «public»
  let i1 ← piece.IMAGE
  let i2 ← i1 * count
  let first ← i - i2
  record.read_images_loop { start := 0#usize, «end» := count } «public»
    (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U32 256#usize))) true first

/-- [ogive::record::read_ids]: loop body 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop_body]
def _root_.ogive.record.read_ids_loop.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) («public» : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16)
  (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done ids)
  | some j =>
    let i3 ←
      transcript.ids_len
        { form := f, row := r, t := i, n := i1, team := i2, blocks := v } j
    let «end» ← «at» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) «public» { start := «at», «end» }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let ids1 ← alloc.vec.Vec.push ids v1
    ok (cont (iter1, ids1, «end»))

/-- [ogive::record::read_ids]: loop 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop]
def _root_.ogive.record.read_ids_loop
  (iter : core.ops.range.Range Std.U16) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  («public» : Slice Std.U8) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, ids1, at1) => record.read_ids_loop.body f r i i1 i2 v «public»
      iter1 ids1 at1)
    (iter, ids, «at»)

/-- [ogive::record::read_ids]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.read_ids
  (terms : describe.Terms) («public» : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i ← terms.n + 1#u16
  record.read_ids_loop { start := 1#u16, «end» := i } terms.form terms.row
    terms.t terms.n terms.team terms.blocks «public» (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8)) 96#usize

/-- [ogive::record::key_name]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.key_name
  (did : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  («public» : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 103#u8, 114#u8, 111#u8, 117#u8, 112#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice did)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice view)
  let f2 ← frame.Framed.part f1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 117#u8, 98#u8, 108#u8, 105#u8, 99#u8 ]))
  let f3 ← frame.hk s3
  let f4 ← frame.Framed.part f3 «public»
  let a ← frame.Framed.public 64#usize f4
  let s4 ← lift (Array.to_slice a)
  let f5 ← frame.Framed.part f2 s4
  frame.Framed.public 64#usize f5

/-- [ogive::record::read]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.read
  (d : describe.Description) (view : Array Std.U8 64#usize)
  («public» : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let rho := Array.repeat 32#usize 0#u8
  let sid := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «public» { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut sid)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) «public» { start := 32#usize, «end» := 96#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let i := alloc.vec.Vec.len d.terms.blocks
  let (images, fine) ← record.read_images i «public»
  if fine
  then
    let gid ← record.key_name d.did view «public»
    let rho1 := to_slice_mut_back s2
    let sid1 := to_slice_mut_back1 s5
    let v ← record.read_ids d.terms «public»
    group.Group.new d.terms d.did gid rho1 sid1 v images
  else ok (core.result.Result.Err Abort.Malformed)

/-- [ogive::record::certified]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.certified
  (gid : Array Std.U8 64#usize) (i : Std.U16) (boxed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
        ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let f3 ← frame.Framed.part f2 boxed
  frame.Framed.public 64#usize f3

/-- [ogive::record::read_boxes]: loop body 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop_body]
def _root_.ogive.record.read_boxes_loop.body
  (v : alloc.vec.Vec Std.U8) (f : params.Form) (r : params.Row) (i : Std.U16)
  (i1 : Std.U16) (i2 : Std.U16) (v1 : alloc.vec.Vec Std.U16)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (gid : Array Std.U8 64#usize) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16)
  (boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fine : Bool)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (boxes, fine))
  | some j =>
    let i3 ←
      record.secret_len
        { form := f, row := r, t := i, n := i1, team := i2, blocks := v1 } j
    let i4 ← «at» + i3
    let «end» ← i4 + 64#usize
    let boxed ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» }
    let i5 ← «end» + ext.SIGNATURE
    let sig ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «end», «end» := i5 }
    let fine1 : Bool ←
      if fine
      then
        do
        let s ←
          describe.Description.key
            {
              bytes := v,
              terms :=
                {
                  form := f,
                  row := r,
                  t := i,
                  n := i1,
                  team := i2,
                  blocks := v1
                },
              keys := v2,
              did := a
            } j
        let s1 ←
          lift (Array.to_slice
            (Array.make 7#usize [
              99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
              ]))
        let a1 ← record.certified gid j boxed
        let s2 ← lift (Array.to_slice a1)
        describe.identity_verify s s1 s2 sig
      else ok false
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 boxed
    let boxes1 ← alloc.vec.Vec.push boxes v3
    let at1 ← «end» + ext.SIGNATURE
    ok (cont (iter1, boxes1, fine1, at1))

/-- [ogive::record::read_boxes]: loop 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop]
def _root_.ogive.record.read_boxes_loop
  (iter : core.ops.range.Range Std.U16) (v : alloc.vec.Vec Std.U8)
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v1 : alloc.vec.Vec Std.U16)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (gid : Array Std.U8 64#usize) (b : Slice Std.U8)
  (boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fine : Bool)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, boxes1, fine1, at1) => record.read_boxes_loop.body v f r i i1
      i2 v1 v2 a gid b iter1 boxes1 fine1 at1)
    (iter, boxes, fine, «at»)

/-- [ogive::record::read_boxes]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.read_boxes
  (d : describe.Description) (gid : Array Std.U8 64#usize) (b : Slice Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  let i ← d.terms.n + 1#u16
  record.read_boxes_loop { start := 1#u16, «end» := i } d.bytes d.terms.form
    d.terms.row d.terms.t d.terms.n d.terms.team d.terms.blocks d.keys 
    d.did gid b (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true 0#usize

/-- [ogive::record::certified_len]: loop body 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop_body]
def _root_.ogive.record.certified_len_loop.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.U16) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done len)
  | some j =>
    let i3 ←
      record.secret_len
        { form := f, row := r, t := i, n := i1, team := i2, blocks := v } j
    let i4 ← i3 + 64#usize
    let i5 ← i4 + ext.SIGNATURE
    let len1 ← len + i5
    ok (cont (iter1, len1))

/-- [ogive::record::certified_len]: loop 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop]
def _root_.ogive.record.certified_len_loop
  (iter : core.ops.range.Range Std.U16) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => record.certified_len_loop.body f r i i1 i2 v iter1
      len1)
    (iter, len)

/-- [ogive::record::certified_len]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.certified_len (terms : describe.Terms) : Result Std.Usize := do
  let i ← terms.n + 1#u16
  record.certified_len_loop { start := 1#u16, «end» := i } terms.form 
    terms.row terms.t terms.n terms.team terms.blocks 0#usize

/-- [ogive::record::public_len]: loop body 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop_body]
def _root_.ogive.record.public_len_loop.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.U16) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done len)
  | some j =>
    let i3 ←
      transcript.ids_len
        { form := f, row := r, t := i, n := i1, team := i2, blocks := v } j
    let len1 ← len + i3
    ok (cont (iter1, len1))

/-- [ogive::record::public_len]: loop 0:
    Source: 'ogive/src/record.rs' -/
@[rust_loop]
def _root_.ogive.record.public_len_loop
  (iter : core.ops.range.Range Std.U16) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => record.public_len_loop.body f r i i1 i2 v iter1 len1)
    (iter, len)

/-- [ogive::record::public_len]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.public_len (terms : describe.Terms) : Result Std.Usize := do
  let i := alloc.vec.Vec.len terms.blocks
  let i1 ← piece.IMAGE
  let i2 ← i1 * i
  let len ← 96#usize + i2
  let i3 ← terms.n + 1#u16
  record.public_len_loop { start := 1#u16, «end» := i3 } terms.form terms.row
    terms.t terms.n terms.team terms.blocks len

/-- [ogive::record::check]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.check
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result record.Checked Abort)
  := do
  let r ← describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len description
    let i1 ← lift (UScalar.cast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let head ← pack.join s description
    let i2 := Slice.len data
    let i3 := alloc.vec.Vec.len head
    if i2 < i3
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i4 := alloc.vec.Vec.len head
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) data
          { «end» := i4 }
      let s2 := alloc.vec.Vec.deref head
      let b ← wipe.same s1 s2
      if b
      then
        let i5 := alloc.vec.Vec.len head
        let «at» ← i5 + 64#usize
        let i6 ← record.public_len val.terms
        let «end» ← «at» + i6
        let i7 := Slice.len data
        let i8 ← record.certified_len val.terms
        let i9 ← «end» + i8
        if i7 != i9
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let view := Array.repeat 64#usize 0#u8
          let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut view)
          let i10 ← «at» - 64#usize
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
              { start := i10, «end» := «at» }
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          let view1 := to_slice_mut_back s5
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
              { start := «at», «end» }
          let a1 ← record.key_name val.did view1 s6
          let s7 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data
              { start := «end» }
          let (boxes, fine) ← record.read_boxes val a1 s7
          if fine
          then
            let s8 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
                { start := «at», «end» }
            let r1 ← record.read val view1 s8
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok
                { g := val1, description := val, boxes })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                record.Checked (core.convert.FromSame Abort) residual
          else ok (core.result.Result.Err Abort.Nobody)
      else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      record.Checked (core.convert.FromSame Abort) residual

/-- [ogive::record::group]:
    Source: 'ogive/src/record.rs' -/
def _root_.ogive.record.group
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← record.check description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val.g)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

end ogive
