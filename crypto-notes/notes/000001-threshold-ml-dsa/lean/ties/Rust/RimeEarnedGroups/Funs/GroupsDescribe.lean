-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedGroups.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::describe::HEAD]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.describe.HEAD : Result Std.Usize := do
  let i ← 5#usize + 8#usize
  i + 64#usize

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::keys_at]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.keys_at
  (self : groups.describe.Description) : Result Std.Usize := do
  let i ← lift (core.convert.num.FromUsizeBool.from self.dealt)
  let i1 ← capped.ext.IDENTITY * i
  let i2 ← groups.describe.HEAD
  i2 + i1

/-- [rime_earned::groups::describe::ENROLMENT]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.describe.ENROLMENT : Result Std.Usize :=
  capped.ext.IDENTITY + capped.ext.KEM

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::both]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.both
  (self : groups.describe.Description) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i ← groups.describe.Description.keys_at self
  let i1 ← groups.describe.ENROLMENT
  let i2 ← i1 * j
  let «at» ← i + i2
  let i3 ← groups.describe.ENROLMENT
  let i4 ← «at» + i3
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.bytes { start := «at», «end» := i4 }

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::identity]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.identity
  (self : groups.describe.Description) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let s ← groups.describe.Description.both self j
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s { «end» := capped.ext.IDENTITY }

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::dealer]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.dealer
  (self : groups.describe.Description) : Result (Slice Std.U8) := do
  let i ← groups.describe.Description.keys_at self
  let i1 ← groups.describe.HEAD
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.bytes { start := i1, «end» := i }

/-- [rime_earned::groups::describe::identity_seed]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.identity_seed
  (seed : Array Std.U8 64#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 101#u8, 110#u8, 114#u8,
        111#u8, 108#u8, 45#u8, 105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8,
        116#u8, 121#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← mldsa.keccak.Xof.finish x1
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a1 := index_mut_back s4
  ok a1

/-- [rime_earned::groups::describe::dealer_key]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.dealer_key
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice a)
  let b ← capped.wipe.same s s1
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let w ← groups.describe.identity_seed seed
    let vk ← capped.ext.identity w
    let i := alloc.vec.Vec.len vk
    if i = capped.ext.IDENTITY
    then ok (core.result.Result.Ok vk)
    else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::kem]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.kem
  (self : groups.describe.Description) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let s ← groups.describe.Description.both self j
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice
    Std.U8) s { start := capped.ext.IDENTITY }

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::fresh_keys]: loop body 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.describe.Description.fresh_keys_loop.body
  (self : groups.describe.Description) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some l =>
    let s ← groups.describe.Description.identity self j
    let s1 ← groups.describe.Description.identity self l
    let b ← capped.wipe.same s s1
    let b1 : Bool ←
      if b
      then ok false
      else
        do
        let s2 ← groups.describe.Description.kem self j
        let s3 ← groups.describe.Description.kem self l
        let b2 ← capped.wipe.same s2 s3
        ok (¬ b2)
    ok (cont (iter1, fine && b1))

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::fresh_keys]: loop 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.describe.Description.fresh_keys_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.describe.Description)
  (j : Std.Usize) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => groups.describe.Description.fresh_keys_loop.body
      self j iter1 fine1)
    (iter, fine)

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::fresh_keys]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.fresh_keys
  (self : groups.describe.Description) (j : Std.Usize) : Result Bool := do
  let s ← groups.describe.Description.identity self j
  let s1 ← groups.describe.Description.dealer self
  let b ← capped.wipe.same s s1
  groups.describe.Description.fresh_keys_loop { start := 0#usize, «end» := j }
    self j (¬ b)

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::distinct]: loop body 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.describe.Description.distinct_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some j =>
    let b1 ←
      groups.describe.Description.fresh_keys
        { bytes := v, «class» := c, did := a, dealt := b } j
    ok (cont (iter1, fine && b1))

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::distinct]: loop 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.describe.Description.distinct_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool) (fine : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => groups.describe.Description.distinct_loop.body v c a
      b iter1 fine1)
    (iter, fine)

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::distinct]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.distinct
  (self : groups.describe.Description) : Result Bool := do
  let i ← groups.class.Class.n self.class
  groups.describe.Description.distinct_loop { start := 0#usize, «end» := i }
    self.bytes self.class self.did self.dealt true

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::invalid]: loop body 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.describe.Description.invalid_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some j =>
    let i ← groups.class.Class.n c
    if failed = i
    then
      let s ←
        groups.describe.Description.kem
          { bytes := v, «class» := c, did := a, dealt := b } j
      let b1 ← capped.ext.kem_valid s
      if b1
      then ok (cont (iter1, failed))
      else ok (cont (iter1, j))
    else ok (cont (iter1, failed))

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::invalid]: loop 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.describe.Description.invalid_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (failed : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, failed1) => groups.describe.Description.invalid_loop.body v c
      a b iter1 failed1)
    (iter, failed)

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::invalid]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.invalid
  (self : groups.describe.Description) : Result Std.Usize := do
  let failed ← groups.class.Class.n self.class
  let i ← groups.class.Class.n self.class
  groups.describe.Description.invalid_loop { start := 0#usize, «end» := i }
    self.bytes self.class self.did self.dealt failed

/-- [rime_earned::groups::describe::DEAL]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.describe.DEAL : Std.U8 := 2#u8

/-- [rime_earned::groups::describe::RUNS]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.describe.RUNS : Std.U8 := 1#u8

/-- [rime_earned::groups::describe::VERSION]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.describe.VERSION : Std.U8 := 5#u8

/-- [rime_earned::groups::describe::read_class]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.read_class
  (b : Slice Std.U8) :
  Result (core.result.Result groups.class.Class Abort)
  := do
  let i ← Slice.index_usize b 2#usize
  let o ← params.Row.find i
  let «class» ←
    match o with
    | none => ok none
    | some row => groups.class.Class.of row
  match «class» with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some class1 =>
    let i1 ← Slice.index_usize b 3#usize
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    let i3 ← groups.class.Class.t class1
    let sizes : Bool ←
      if i2 = i3
      then
        do
        let i4 ← Slice.index_usize b 4#usize
        let i5 ← lift (core.convert.num.FromUsizeU8.from i4)
        let i6 ← groups.class.Class.n class1
        ok (i5 = i6)
      else ok false
    let i4 ← Slice.index_usize b 0#usize
    if i4 != groups.describe.VERSION
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i5 ← Slice.index_usize b 1#usize
      if i5 != groups.describe.RUNS
      then
        let i6 ← Slice.index_usize b 1#usize
        if i6 != groups.describe.DEAL
        then ok (core.result.Result.Err Abort.Malformed)
        else
          if sizes
          then
            let i7 ← groups.describe.HEAD
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := 13#usize, «end» := i7 }
            let a ← groups.class.Class.digest class1
            let s1 ← lift (Array.to_slice a)
            let b1 ← capped.wipe.same s s1
            if b1
            then ok (core.result.Result.Ok class1)
            else ok (core.result.Result.Err Abort.Refused)
          else ok (core.result.Result.Err Abort.Malformed)
      else
        if sizes
        then
          let i6 ← groups.describe.HEAD
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 13#usize, «end» := i6 }
          let a ← groups.class.Class.digest class1
          let s1 ← lift (Array.to_slice a)
          let b1 ← capped.wipe.same s s1
          if b1
          then ok (core.result.Result.Ok class1)
          else ok (core.result.Result.Err Abort.Refused)
        else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::groups::describe::description_id]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.description_id
  (description : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        100#u8, 101#u8, 115#u8, 99#u8, 114#u8, 105#u8, 112#u8, 116#u8, 105#u8,
        111#u8, 110#u8
        ]))
  let x ← groups.draw.hk s
  let x1 ← mldsa.keccak.Xof.with x description
  mldsa.keccak.Xof.digest64 x1

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::read]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.read
  (b : Slice Std.U8) :
  Result (core.result.Result groups.describe.Description Abort)
  := do
  let i := Slice.len b
  let i1 ← groups.describe.HEAD
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let r ← groups.describe.read_class b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 b
      let a ← groups.describe.description_id b
      let i2 ← Slice.index_usize b 1#usize
      let i3 := Slice.len b
      let i4 ←
        groups.describe.Description.keys_at
          {
            bytes := v,
            «class» := val,
            did := a,
            dealt := (i2 = groups.describe.DEAL)
          }
      let i5 ← groups.class.Class.n val
      let i6 ← groups.describe.ENROLMENT
      let i7 ← i6 * i5
      let i8 ← i4 + i7
      if i3 != i8
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let invalid ←
          groups.describe.Description.invalid
            {
              bytes := v,
              «class» := val,
              did := a,
              dealt := (i2 = groups.describe.DEAL)
            }
        let i9 ← groups.class.Class.n val
        if invalid < i9
        then
          let i10 ← lift (UScalar.cast .U16 invalid)
          ok (core.result.Result.Err (Abort.Party i10))
        else
          let b1 ←
            groups.describe.Description.distinct
              {
                bytes := v,
                «class» := val,
                did := a,
                dealt := (i2 = groups.describe.DEAL)
              }
          if b1
          then
            ok (core.result.Result.Ok
              {
                bytes := v,
                «class» := val,
                did := a,
                dealt := (i2 = groups.describe.DEAL)
              })
          else ok (core.result.Result.Err Abort.Nobody)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        groups.describe.Description (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::place_of]: loop body 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.describe.Description.place_of_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (own : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let s ←
      groups.describe.Description.both
        { bytes := v, «class» := c, did := a, dealt := b } j
    let b1 ← capped.wipe.same s own
    if b1
    then ok (cont (iter1, j))
    else ok (cont (iter1, found))

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::place_of]: loop 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.describe.Description.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (own : Slice Std.U8) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => groups.describe.Description.place_of_loop.body v c
      a b own iter1 found1)
    (iter, found)

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::place_of]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.place_of
  (self : groups.describe.Description) (own : Slice Std.U8) :
  Result Std.Usize
  := do
  let found ← groups.class.Class.n self.class
  let i ← groups.class.Class.n self.class
  groups.describe.Description.place_of_loop { start := 0#usize, «end» := i }
    self.bytes self.class self.did self.dealt own found

/-- [rime_earned::groups::describe::kem_seed]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.kem_seed
  (seed : Array Std.U8 64#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 101#u8, 110#u8, 114#u8,
        111#u8, 108#u8, 45#u8, 107#u8, 101#u8, 109#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← mldsa.keccak.Xof.finish x1
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a1 := index_mut_back s4
  ok a1

/-- [rime_earned::groups::describe::enrol]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.enrol
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← groups.describe.dealer_key seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let vk ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
    let s := alloc.vec.Vec.deref vk
    let w ← groups.describe.kem_seed seed
    let v ← capped.ext.kem_public w
    let w1 ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let s1 := alloc.vec.Vec.deref w1
    let v1 ← pack.join s s1
    ok (core.result.Result.Ok v1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::describe::{rime_earned::groups::describe::Description}::party_of]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Description.party_of
  (self : groups.describe.Description) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let r ← groups.describe.enrol seed
  match r with
  | core.result.Result.Ok own =>
    let w ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) own
    let s := alloc.vec.Vec.deref w
    let i ← groups.describe.Description.place_of self s
    let i1 ← groups.class.Class.n self.class
    if i < i1
    then ok (core.result.Result.Ok i)
    else ok (core.result.Result.Err Abort.Fault)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::groups::describe::{impl core::clone::Clone for rime_earned::groups::describe::Use}::clone]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Use.Insts.CoreCloneClone.clone
  (self : groups.describe.Use) : Result groups.describe.Use := do
  match self with
  | groups.describe.Use.Runs => ok groups.describe.Use.Runs
  | groups.describe.Use.Deal __self_0 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_0
    ok (groups.describe.Use.Deal v)

/-- Trait implementation: [rime_earned::groups::describe::{impl core::clone::Clone for rime_earned::groups::describe::Use}]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[reducible]
def _root_.rime_earned.groups.describe.Use.Insts.CoreCloneClone : core.clone.Clone
  groups.describe.Use := {
  clone := groups.describe.Use.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::groups::describe::{impl core::marker::StructuralPartialEq for rime_earned::groups::describe::Use}]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[reducible]
def _root_.rime_earned.groups.describe.Use.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq groups.describe.Use := {
}

/-- [rime_earned::groups::describe::{impl core::cmp::PartialEq<rime_earned::groups::describe::Use> for rime_earned::groups::describe::Use}::eq]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Use.Insts.CoreCmpPartialEqUse.eq
  (self : groups.describe.Use) (other : groups.describe.Use) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | groups.describe.Use.Runs => ok true
    | groups.describe.Use.Deal __self_0 =>
      match other with
      | groups.describe.Use.Runs => ok true
      | groups.describe.Use.Deal __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
  else ok false

/-- Trait implementation: [rime_earned::groups::describe::{impl core::cmp::PartialEq<rime_earned::groups::describe::Use> for rime_earned::groups::describe::Use}]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[reducible]
impl_def groups.describe.Use.Insts.CoreCmpPartialEqUse : core.cmp.PartialEq
  groups.describe.Use groups.describe.Use := {
  eq := groups.describe.Use.Insts.CoreCmpPartialEqUse.eq
  ne := core.cmp.PartialEq.ne.trait_default
    groups.describe.Use.Insts.CoreCmpPartialEqUse
}

/-- [rime_earned::groups::describe::{impl core::cmp::Eq for rime_earned::groups::describe::Use}::assert_fields_are_eq]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Use.Insts.CoreCmpEq.assert_fields_are_eq
  (self : groups.describe.Use) : Result Unit := do
  ok ()

/-- Trait implementation: [rime_earned::groups::describe::{impl core::cmp::Eq for rime_earned::groups::describe::Use}]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[reducible]
def _root_.rime_earned.groups.describe.Use.Insts.CoreCmpEq : core.cmp.Eq groups.describe.Use := {
  partialEqInst := groups.describe.Use.Insts.CoreCmpPartialEqUse
  assert_fields_are_eq :=
    groups.describe.Use.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime_earned::groups::describe::{impl core::fmt::Debug for rime_earned::groups::describe::Use}::fmt]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.Use.Insts.CoreFmtDebug.fmt
  (self : groups.describe.Use) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | groups.describe.Use.Runs => core.fmt.Formatter.write_str f (Rust.toStr "Runs")
  | groups.describe.Use.Deal __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
        __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Deal") __self_01

/-- Trait implementation: [rime_earned::groups::describe::{impl core::fmt::Debug for rime_earned::groups::describe::Use}]
    Source: 'rime-earned/src/groups/describe.rs' -/
@[reducible]
def _root_.rime_earned.groups.describe.Use.Insts.CoreFmtDebug : core.fmt.Debug groups.describe.Use
  := {
  fmt := groups.describe.Use.Insts.CoreFmtDebug.fmt
}

/-- [rime_earned::groups::describe::whole]: loop body 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.describe.whole_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let v ← Slice.index_usize keys j
    let i := alloc.vec.Vec.len v
    let i1 ← groups.describe.ENROLMENT
    ok (cont (iter1, ok1 && (i = i1)))

/-- [rime_earned::groups::describe::whole]: loop 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.describe.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => groups.describe.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [rime_earned::groups::describe::whole]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.whole
  (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  groups.describe.whole_loop { start := 0#usize, «end» := i } keys true

/-- [rime_earned::groups::describe::use_bytes]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.use_bytes
  (purpose : groups.describe.Use) :
  Result (Std.U8 × (alloc.vec.Vec Std.U8))
  := do
  match purpose with
  | groups.describe.Use.Runs =>
    ok (groups.describe.RUNS, alloc.vec.Vec.new Std.U8)
  | groups.describe.Use.Deal vk =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 vk
    ok (groups.describe.DEAL, v)

/-- [rime_earned::groups::describe::describe]: loop body 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.describe.describe_loop.body
  (enrolments : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize enrolments j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::groups::describe::describe]: loop 0:
    Source: 'rime-earned/src/groups/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.describe.describe_loop
  (iter : core.ops.range.Range Std.Usize)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => groups.describe.describe_loop.body enrolments iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::describe::describe]:
    Source: 'rime-earned/src/groups/describe.rs' -/
def _root_.rime_earned.groups.describe.describe
  (row : params.Row) (purpose : groups.describe.Use) (serial : Std.U64)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (byte, dealer) ← groups.describe.use_bytes purpose
  let o ← groups.class.Class.of row
  match o with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some «class» =>
    let b ← groups.describe.whole enrolments
    if b
    then
      let i := alloc.vec.Vec.len dealer
      let i1 ←
        lift (core.convert.num.FromUsizeBool.from (byte =
          groups.describe.DEAL))
      let i2 ← capped.ext.IDENTITY * i1
      if i != i2
      then ok (alloc.vec.Vec.new Std.U8)
      else
        let i3 ← lift (UScalar.cast .U8 row.t)
        let i4 ← lift (UScalar.cast .U8 row.n)
        let s ←
          lift (Array.to_slice
            (Array.make 5#usize [
              groups.describe.VERSION, byte, row.number, i3, i4
              ]))
        let a ← lift (core.num.U64.to_le_bytes serial)
        let s1 ← lift (Array.to_slice a)
        let out ← pack.join s s1
        let a1 ← groups.class.Class.digest «class»
        let s2 ← lift (Array.to_slice a1)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
        let s3 := alloc.vec.Vec.deref dealer
        let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
        let i5 := Slice.len enrolments
        groups.describe.describe_loop { start := 0#usize, «end» := i5 }
          enrolments out2
    else ok (alloc.vec.Vec.new Std.U8)

end rime_earned
