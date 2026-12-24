-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Label
import Rust.Freshet.Funs.Setting
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::members::VOUCH]
    Source: 'freshet/src/members.rs' -/
@[global_simps, irreducible] def _root_.freshet.members.VOUCH : Std.U8 := 13#u8

/-- [freshet::members::signature]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.signature
  (setting1 : setting.Setting) (list : Slice Std.U8) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i ← setting.Setting.list_len setting1 j
  let i1 ← setting.Setting.list_len setting1 j
  let i2 ← i1 + nilas.suite.SIG_LEN
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) list { start := i, «end» := i2 }

/-- [freshet::members::signers]: loop body 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop_body]
def _root_.freshet.members.signers_loop.body
  (list : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (who : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done who)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← 2#usize + i1
    let i3 ← Slice.index_usize list i2
    let i4 ← i % 8#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u8)
    if i6 = 1#u8
    then
      let i7 ← i + 1#usize
      let who1 ← alloc.vec.Vec.push who i7
      ok (cont (iter1, who1))
    else ok (cont (iter1, who))

/-- [freshet::members::signers]: loop 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop]
def _root_.freshet.members.signers_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U8)
  (who : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, who1) => members.signers_loop.body list iter1 who1)
    (iter, who)

/-- [freshet::members::signers]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.signers
  (setting1 : setting.Setting) (count : Std.Usize) (list : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  if count > setting1.n
  then ok none
  else
    let i := Slice.len list
    let i1 ← setting.Setting.list_len setting1 count
    if i != i1
    then ok none
    else
      let i2 ← Slice.index_usize list 0#usize
      if i2 != 0#u8
      then ok none
      else
        let i3 ← Slice.index_usize list 1#usize
        let i4 ← lift (UScalar.cast .Usize i3)
        if i4 != setting1.n
        then ok none
        else
          let i5 ← setting1.n + 7#usize
          let i6 ← i5 / 8#usize
          let i7 ← 8#usize * i6
          let who ←
            members.signers_loop { start := 0#usize, «end» := i7 } list
              (alloc.vec.Vec.new Std.Usize)
          let i8 := alloc.vec.Vec.len who
          if i8 = count
          then
            if count = 0#usize
            then ok (some who)
            else
              let i9 ← count - 1#usize
              let i10 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) who i9
              if i10 <= setting1.n
              then ok (some who)
              else ok none
          else ok none

/-- [freshet::members::{freshet::members::Members}::message]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.Members.message
  (self : members.Members) (i : Std.Usize) (body : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.frame)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← lift (core.num.U32.wrapping_sub i1 1#u32)
  let a ← lift (core.num.U32.to_be_bytes i2)
  let s1 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 body

/-- [freshet::members::{freshet::members::Members}::verify]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.Members.verify
  (self : members.Members) (i : Std.Usize) (body : Slice Std.U8)
  (signature : Slice Std.U8) :
  Result Bool
  := do
  if i = 0#usize
  then ok false
  else
    let i1 := alloc.vec.Vec.len self.keys
    let i2 ← i1 / nilas.suite.PK_LEN
    if i > i2
    then ok false
    else
      let i3 ← i - 1#usize
      let i4 ← nilas.suite.PK_LEN * i3
      let i5 ← nilas.suite.PK_LEN * i
      let key ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          self.keys { start := i4, «end» := i5 }
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v ← members.Members.message self i body
      let s1 := alloc.vec.Vec.deref v
      nilas.ext.verify mldsa.params.Set.MlDsa65 key s s1 signature

/-- [freshet::members::{freshet::members::Members}::fit]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.Members.fit
  (self : members.Members) (setting1 : setting.Setting) : Result Bool := do
  let i := alloc.vec.Vec.len self.keys
  let i1 ← nilas.suite.PK_LEN * setting1.n
  ok (i = i1)

/-- [freshet::members::{freshet::members::Members}::check]: loop body 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop_body]
def _root_.freshet.members.Members.check_loop.body
  (self : members.Members) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32)
  (i7 : Std.Usize) (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (body : Slice Std.U8) (list : Slice Std.U8) (who : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    if good
    then
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          who j
      let s ←
        members.signature
          {
            n := i,
            f := i1,
            t := i2,
            slots := i3,
            degree := i4,
            groups := i5,
            bits := i6,
            span := i7,
            nonce_second := a,
            inverses := v
          } list j
      let good1 ← members.Members.verify self i8 body s
      ok (cont (iter1, good1))
    else ok (cont (iter1, false))

/-- [freshet::members::{freshet::members::Members}::check]: loop 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop]
def _root_.freshet.members.Members.check_loop
  (iter : core.ops.range.Range Std.Usize) (self : members.Members)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (body : Slice Std.U8)
  (list : Slice Std.U8) (who : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => members.Members.check_loop.body self i i1 i2 i3 i4
      i5 i6 i7 a v body list who iter1 good1)
    (iter, good)

/-- [freshet::members::{freshet::members::Members}::check]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.Members.check
  (self : members.Members) (setting1 : setting.Setting) (body : Slice Std.U8)
  (count : Std.Usize) (list : Slice Std.U8) :
  Result Bool
  := do
  let b ← members.Members.fit self setting1
  if b
  then
    let o ← members.signers setting1 count list
    match o with
    | none => ok false
    | some who =>
      members.Members.check_loop { start := 0#usize, «end» := count } self
        setting1.n setting1.f setting1.t setting1.slots setting1.degree
        setting1.groups setting1.bits setting1.span setting1.nonce_second
        setting1.inverses body list who (count > setting1.f)
  else ok false

/-- [freshet::members::LOCKED]
    Source: 'freshet/src/members.rs' -/
@[global_simps, irreducible] def _root_.freshet.members.LOCKED : Std.U8 := 12#u8

/-- [freshet::members::RETIRE]
    Source: 'freshet/src/members.rs' -/
@[global_simps, irreducible] def _root_.freshet.members.RETIRE : Std.U8 := 14#u8

/-- [freshet::members::JOIN]
    Source: 'freshet/src/members.rs' -/
@[global_simps, irreducible] def _root_.freshet.members.JOIN : Std.U8 := 15#u8

/-- [freshet::members::same]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.same
  (keys : Slice Std.U8) (i : Std.Usize) (j : Std.Usize) : Result Bool := do
  let i1 ← nilas.suite.PK_LEN * i
  let i2 ← i + 1#usize
  let i3 ← nilas.suite.PK_LEN * i2
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) keys { start := i1, «end» := i3 }
  let i4 ← nilas.suite.PK_LEN * j
  let i5 ← j + 1#usize
  let i6 ← nilas.suite.PK_LEN * i5
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) keys { start := i4, «end» := i6 }
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1

/-- [freshet::members::repeats]: loop body 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop_body]
def _root_.freshet.members.repeats_loop.body
  (keys : Slice Std.U8) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let b ← members.same keys i j
    if b
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [freshet::members::repeats]: loop 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop]
def _root_.freshet.members.repeats_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice Std.U8) (i : Std.Usize)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => members.repeats_loop.body keys i iter1 found1)
    (iter, found)

/-- [freshet::members::repeats]:
    Source: 'freshet/src/members.rs' -/
@[reducible]
def _root_.freshet.members.repeats (keys : Slice Std.U8) (i : Std.Usize) : Result Bool := do
  members.repeats_loop { start := 0#usize, «end» := i } keys i false

/-- [freshet::members::{freshet::members::Members}::distinct]: loop body 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop_body]
def _root_.freshet.members.Members.distinct_loop.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let b ← members.repeats s i
    if b
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [freshet::members::{freshet::members::Members}::distinct]: loop 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop]
def _root_.freshet.members.Members.distinct_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => members.Members.distinct_loop.body v iter1 good1)
    (iter, good)

/-- [freshet::members::{freshet::members::Members}::distinct]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.Members.distinct (self : members.Members) : Result Bool := do
  let i := alloc.vec.Vec.len self.keys
  let i1 ← i / nilas.suite.PK_LEN
  members.Members.distinct_loop { start := 0#usize, «end» := i1 } self.keys
    true

/-- [freshet::members::{freshet::members::Members}::new]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.Members.new
  (setting1 : setting.Setting) (frame : Array Std.U8 61#usize)
  (keys : Slice Std.U8) :
  Result (core.result.Result members.Members Abort)
  := do
  let i := Slice.len keys
  let i1 ← nilas.suite.PK_LEN * setting1.n
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 keys
    let s ← lift (Array.to_slice frame)
    let a ← label.members setting1.n keys s
    let b ← members.Members.distinct { frame, keys := v, hash := a }
    if b
    then ok (core.result.Result.Ok { frame, keys := v, hash := a })
    else ok (core.result.Result.Err Abort.Members)

/-- [freshet::members::head]: loop body 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop_body]
def _root_.freshet.members.head_loop.body
  (who : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize who j
    let i1 ← i - 1#usize
    let i2 ← i1 % 8#usize
    let i3 ← 1#u8 <<< i2
    let i4 ← Slice.index_usize who j
    let i5 ← i4 - 1#usize
    let i6 ← i5 / 8#usize
    let i7 ← 2#usize + i6
    let (i8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i7
    let i9 ← lift (i8 ||| i3)
    let out1 := index_mut_back i9
    ok (cont (iter1, out1))

/-- [freshet::members::head]: loop 0:
    Source: 'freshet/src/members.rs' -/
@[rust_loop]
def _root_.freshet.members.head_loop
  (iter : core.ops.range.Range Std.Usize) (who : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => members.head_loop.body who iter1 out1)
    (iter, out)

/-- [freshet::members::head]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.head
  (setting1 : setting.Setting) (who : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← setting.Setting.list_len setting1 0#usize
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) out
      1#usize
  let i1 ← lift (UScalar.cast .U8 setting1.n)
  let i2 := Slice.len who
  let out1 := index_mut_back i1
  members.head_loop { start := 0#usize, «end» := i2 } who out1

/-- [freshet::members::retirement]:
    Source: 'freshet/src/members.rs' -/
def _root_.freshet.members.retirement
  (tab : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) members.RETIRE
  let s ← lift (Array.to_slice tab)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

end freshet
