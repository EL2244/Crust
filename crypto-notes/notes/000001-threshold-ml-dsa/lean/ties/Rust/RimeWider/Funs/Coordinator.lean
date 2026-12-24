-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Group
import Rust.RimeWider.Funs.Pack
import Rust.RimeWider.Funs.Padded
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Piece
import Rust.RimeWider.Funs.Sets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::same]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.same
  (self : coordinator.Session) (g : group.Group) :
  Result (core.result.Result Unit Abort)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g.gid ()
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.gid ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::ready]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.ready
  (self : coordinator.Session) (stage : Std.U8) (values : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  if self.stage = stage
  then
    let i := alloc.vec.Vec.len self.signers
    if values = i
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::expects]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.expects
  (self : coordinator.Session) (g : group.Group) (stage : Std.U8)
  (values : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← coordinator.Session.same self g
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    coordinator.Session.ready self stage values
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::session]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.session
  (self : coordinator.Session) : Result (Array Std.U8 64#usize) := do
  let s := alloc.vec.Vec.deref self.digests
  let s1 := alloc.vec.Vec.deref self.sum
  hash.session self.gid self.mu self.set s s1

/-- [rime_wider::coordinator::leader]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.leader (signers : Slice Std.U16) : Result Std.U16 := do
  let b ← core.slice.Slice.is_empty signers
  if b
  then ok 0#u16
  else Slice.index_usize signers 0#usize

/-- [rime_wider::coordinator::fills]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.fills
  (g : group.Group) (s : Std.U64) (values : Std.Usize) : Result Bool := do
  let signers ← sets.members s
  let s1 := alloc.vec.Vec.deref signers
  let i ← coordinator.leader s1
  let b ← sets.quorum g.row.t g.row.n s i
  if b
  then let i1 := alloc.vec.Vec.len signers
       ok (values = i1)
  else ok false

/-- [rime_wider::coordinator::misfit]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.misfit_loop.body
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some m =>
    if first = 0#u16
    then
      let v ← Slice.index_usize values m
      let i := alloc.vec.Vec.len v
      if i != len
      then let first1 ← Slice.index_usize signers m
           ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [rime_wider::coordinator::misfit]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.misfit_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => coordinator.misfit_loop.body signers values len
      iter1 first1)
    (iter, first)

/-- [rime_wider::coordinator::misfit]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.misfit
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) :
  Result Std.U16
  := do
  let i := Slice.len values
  coordinator.misfit_loop { start := 0#usize, «end» := i } signers values len
    0#u16

/-- [rime_wider::coordinator::require]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.require
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (Abort.Party failed))

/-- [rime_wider::coordinator::silent]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.silent_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some m =>
    let v ← Slice.index_usize values m
    let b ← alloc.vec.Vec.is_empty Global v
    ok (cont (iter1, found || b))

/-- [rime_wider::coordinator::silent]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.silent_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.silent_loop.body values iter1 found1)
    (iter, found)

/-- [rime_wider::coordinator::silent]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.silent
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len values
  let found ←
    coordinator.silent_loop { start := 0#usize, «end» := i } values false
  if found
  then ok (core.result.Result.Err Abort.Nobody)
  else ok (core.result.Result.Ok ())

/-- [rime_wider::coordinator::keep]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.keep_loop.body
  (bits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (all : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i ← Slice.index_usize bits k
    let i1 ← Slice.index_usize all k
    let i2 ← lift (i1 &&& i)
    let s ← Slice.update all k i2
    ok (cont (iter1, s))

/-- [rime_wider::coordinator::keep]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.keep_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U8)
  (bits : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, all1) => coordinator.keep_loop.body bits iter1 all1)
    (iter, all)

/-- [rime_wider::coordinator::keep]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.keep
  (all : Slice Std.U8) (bits : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len all
  coordinator.keep_loop { start := 0#usize, «end» := i } all bits

/-- [rime_wider::coordinator::common]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.common_loop.body
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U16) ((alloc.vec.Vec Std.U8) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, first))
  | some m =>
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let o1 ← pack.take_bits s count
    match o1 with
    | none =>
      if first = 0#u16
      then
        let first1 ← Slice.index_usize signers m
        ok (cont (iter1, all, first1))
      else ok (cont (iter1, all, first))
    | some bits =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
      let s2 := alloc.vec.Vec.deref bits
      let s3 ← coordinator.keep s1 s2
      let all1 := deref_mut_back s3
      ok (cont (iter1, all1, first))

/-- [rime_wider::coordinator::common]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.common_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (all : alloc.vec.Vec Std.U8) (first : Std.U16) :
  Result ((alloc.vec.Vec Std.U8) × Std.U16)
  := do
  loop
    (fun (iter1, all1, first1) => coordinator.common_loop.body signers values
      count iter1 all1 first1)
    (iter, all, first)

/-- [rime_wider::coordinator::common]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.common
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U16)
  := do
  let all ← alloc.vec.from_elem core.clone.CloneU8 1#u8 count
  let i := Slice.len values
  coordinator.common_loop { start := 0#usize, «end» := i } signers values count
    all 0#u16

/-- [rime_wider::coordinator::add_mod_q]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.add_mod_q_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize z l
    let a1 ← Slice.index_usize x l
    let a2 ← mldsa.ring.add_assign a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_wider::coordinator::add_mod_q]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.add_mod_q_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => coordinator.add_mod_q_loop.body x iter1 z1)
    (iter, z)

/-- [rime_wider::coordinator::add_mod_q]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.add_mod_q
  (x : Slice (Array Std.U32 256#usize)) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  coordinator.add_mod_q_loop { start := 0#usize, «end» := i } x z

/-- [rime_wider::coordinator::add_responses]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.add_responses_loop.body
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × Std.U16) (Std.U16 × (Slice (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, z))
  | some j =>
    let v ← Slice.index_usize values j
    let i ← params.RESPONSE
    let i1 ← i * m
    let i2 ← m + 1#usize
    let i3 ← params.RESPONSE
    let i4 ← i3 * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i4 }
    let i5 := Slice.len z
    let part ← pack.take s 23#u32 i5
    let s1 := alloc.vec.Vec.deref part
    let b ← pack.below_q s1
    if b
    then
      let s2 := alloc.vec.Vec.deref part
      let z1 ← coordinator.add_mod_q s2 z
      ok (cont (iter1, z1, first))
    else
      if first = 0#u16
      then
        let first1 ← Slice.index_usize signers j
        ok (cont (iter1, z, first1))
      else ok (cont (iter1, z, first))

/-- [rime_wider::coordinator::add_responses]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.add_responses_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) (first : Std.U16) :
  Result (Std.U16 × (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1, first1) => coordinator.add_responses_loop.body signers
      values m iter1 z1 first1)
    (iter, z, first)

/-- [rime_wider::coordinator::add_responses]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.add_responses
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (m : Std.Usize) (z : Slice (Array Std.U32 256#usize)) :
  Result (Std.U16 × (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len values
  coordinator.add_responses_loop { start := 0#usize, «end» := i } signers
    values m z 0#u16

/-- [rime_wider::coordinator::less_fraction]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.less_fraction_loop.body
  (g : group.Group) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize z l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) g.fraction l
    let a2 ← piece.times_challenge c a1
    let a3 ← mldsa.ring.sub_assign a a2
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_wider::coordinator::less_fraction]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.less_fraction_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (c : Array Std.U32 256#usize) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => coordinator.less_fraction_loop.body g c iter1 z1)
    (iter, z)

/-- [rime_wider::coordinator::less_fraction]:
    Source: 'rime-wider/src/coordinator.rs' -/
@[reducible]
def _root_.rime_wider.coordinator.less_fraction
  (g : group.Group) (c : Array Std.U32 256#usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  coordinator.less_fraction_loop { start := 0#usize, «end» := params.L } g c z

/-- [rime_wider::coordinator::whole]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.whole_loop.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (count : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let i ← Array.index_usize c j
    let i1 ← lift (core.convert.num.FromI128Bool.from (i != 0#u32))
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [rime_wider::coordinator::whole]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.whole_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (count : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, count1) => coordinator.whole_loop.body c iter1 count1)
    (iter, count)

/-- [rime_wider::coordinator::whole]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.whole (c : Array Std.U32 256#usize) : Result Bool := do
  let count ←
    coordinator.whole_loop { start := 0#usize, «end» := 256#usize } c 0#i128
  ok (count = params.TAU)

/-- [rime_wider::coordinator::combine]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.combine
  (g : group.Group) (p : all_live.steer.Pick)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let b ← coordinator.whole p.c
  if b
  then
    let s ← lift (Array.to_slice p.hash)
    let s1 := alloc.vec.Vec.deref p.w1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
    let (b1, s3) ← mldsa.verify.PublicKey.assemble_for g.key p.c s z s1 s2
    if b1
    then let sig1 := deref_mut_back s3
         ok (some sig1)
    else ok none
  else ok none

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::committed]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.Session.committed_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (i : Std.U32) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (digests : alloc.vec.Vec Std.U8)
  (total : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.U32 256#usize))) ((alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digests, total))
  | some m =>
    let v ← Slice.index_usize values m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 64#usize }
    let digests1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s
    let v1 ← Slice.index_usize values m
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := 64#usize }
    let i2 ← params.K * i1
    let v2 ← pack.take s1 i i2
    let s2 := alloc.vec.Vec.deref v2
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut total)
    let s4 ← padded.add s2 i s3
    let total1 := deref_mut_back s4
    ok (cont (iter1, digests1, total1))

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::committed]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.Session.committed_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (i : Std.U32) (i1 : Std.Usize)
  (digests : alloc.vec.Vec Std.U8)
  (total : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, digests1, total1) => coordinator.Session.committed_loop.body
      values i i1 iter1 digests1 total1)
    (iter, digests, total)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::committed]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.committed
  (g : group.Group) (s : Std.U64) (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result coordinator.Session Abort)
  := do
  let signers ← sets.members s
  let s1 := alloc.vec.Vec.deref signers
  let i ← coordinator.leader s1
  let b ← sets.quorum g.row.t g.row.n s i
  if b
  then
    let i1 := Slice.len values
    let i2 := alloc.vec.Vec.len signers
    if i1 != i2
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i3 ← params.Row.padded_len g.row
      let len ← g.row.attempts * i3
      let r ← coordinator.silent values
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref signers
        let i4 ← 64#usize + len
        let i5 ← coordinator.misfit s2 values i4
        let r1 ← coordinator.require i5
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a := Array.repeat 256#usize 0#u32
          let i6 ← params.K * g.row.attempts
          let total ←
            alloc.vec.from_elem (core.clone.CloneArray 256#usize
              core.clone.CloneU32) a i6
          let i7 := Slice.len values
          let (digests, total1) ←
            coordinator.Session.committed_loop
              { start := 0#usize, «end» := i7 } values g.row.bits
              g.row.attempts (alloc.vec.Vec.new Std.U8) total
          let sum ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
          let s3 := alloc.vec.Vec.deref total1
          let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
          let s5 ← pack.put s3 g.row.bits s4 0#usize
          let mu := Array.repeat 64#usize 0#u8
          let sum1 := deref_mut_back s5
          ok (core.result.Result.Ok
            {
              gid := g.gid,
              stage := 1#u8,
              set := s,
              signers,
              digests,
              sum := sum1,
              mu,
              seeds := (alloc.vec.Vec.new Std.U8),
              picks := (alloc.vec.Vec.new all_live.steer.Pick),
              passed := 0#u64,
              tried := 0#u64
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Session (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Session (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::passed]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.impl.passed
  (self : coordinator.Session) : Result Std.U64 := do
  ok self.passed

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::tried]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.impl.tried
  (self : coordinator.Session) : Result Std.U64 := do
  ok self.tried

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::signers]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.impl.signers
  (self : coordinator.Session) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.signers)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::reveal]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.reveal
  (self : coordinator.Session) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    coordinator.Session)
  := do
  let r ← coordinator.Session.same self g
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := alloc.vec.Vec.len self.signers
    let r1 ← coordinator.Session.ready self 1#u8 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← group.Group.mu g ctx msg
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← lift (core.num.U64.to_le_bytes self.set)
        let s ← lift (Array.to_slice a)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let s1 := alloc.vec.Vec.deref self.digests
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
        let s2 := alloc.vec.Vec.deref self.sum
        let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
        ok (core.result.Result.Ok out2, { self with stage := 2#u8, mu := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::revealed]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.Session.revealed_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some m =>
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let seeds1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 seeds s
    ok (cont (iter1, seeds1))

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::revealed]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.Session.revealed_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (seeds : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, seeds1) => coordinator.Session.revealed_loop.body values iter1
      seeds1)
    (iter, seeds)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::revealed]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.revealed
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    coordinator.Session)
  := do
  let r ← coordinator.Session.same self g
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len values
    let r1 ← coordinator.Session.ready self 2#u8 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← coordinator.silent values
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref self.signers
        let i1 ← coordinator.misfit s values 48#usize
        let r3 ← coordinator.require i1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 := Slice.len values
          let seeds ←
            coordinator.Session.revealed_loop { start := 0#usize, «end» := i2 }
              values (alloc.vec.Vec.new Std.U8)
          let s1 := alloc.vec.Vec.deref self.signers
          let s2 := alloc.vec.Vec.deref self.digests
          let s3 := alloc.vec.Vec.deref seeds
          let i3 ← padded.unopened g s1 s2 s3
          let r4 ← coordinator.require i3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 seeds
            ok (core.result.Result.Ok seeds,
              { self with stage := 3#u8, seeds := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r5, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::flagged]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.Session.flagged_loop.body
  (v : alloc.vec.Vec Std.U16) (v1 : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8) (i : Std.U8)
  (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a1 : Array (Std.U64 × Std.U64) 2#usize)
  (a2 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a3 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v4 : alloc.vec.Vec (Array Std.U32 256#usize)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U64)
  (v7 : alloc.vec.Vec (Array Std.I32 256#usize)) (t1 : all_live.steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (a7 : Array Std.U64 64#usize)
  (all : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v8 : alloc.vec.Vec all_live.steer.Pick) (i10 : Std.U64)
  (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    all_live.steer.Pick) × Std.U64 × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    all_live.steer.Pick) × Std.U64 × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v8, i10, request))
  | some k =>
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) all k
    let i12 ← lift (core.convert.num.FromU64U8.from i11)
    let i13 ← i10 + i12
    let i14 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) all k
    if i14 = 1#u8
    then
      let i15 := alloc.vec.Vec.len v8
      if i15 < params.ANSWERS
      then
        let s2 := alloc.vec.Vec.deref v
        let s3 := alloc.vec.Vec.deref v1
        let s4 := alloc.vec.Vec.deref v2
        let w ←
          padded.open
            {
              row :=
                {
                  form := i,
                  t := i1,
                  n := i2,
                  f := i3,
                  family := i4,
                  grid := i5,
                  piece := a1,
                  noise := a2,
                  estimates := e,
                  test := t,
                  variance := i6,
                  bits := i7,
                  hidden := i8,
                  attempts := i9,
                  proved := b
                },
              gid := a3,
              pk := v3,
              key := pk,
              fraction := v4,
              salt := a4,
              head := a5,
              origin := a6,
              digests := v5,
              holders := v6,
              low := v7,
              steer := t1,
              nonce := s,
              pad := s1,
              trials := a7
            } s2 s3 s4 k 1#usize
        let s5 := alloc.vec.Vec.deref w
        let o1 ← all_live.steer.steer t1 i8 a s5
        match o1 with
        | none => ok (cont (iter1, v8, i13, request))
        | some p =>
          let v9 ← alloc.vec.Vec.push v8 p
          let i16 ← lift (UScalar.cast .U16 k)
          let a8 ← lift (core.num.U16.to_le_bytes i16)
          let s6 ← lift (Array.to_slice a8)
          let request1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s6
          ok (cont (iter1, v9, i13, request1))
      else ok (cont (iter1, v8, i13, request))
    else ok (cont (iter1, v8, i13, request))

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::flagged]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.Session.flagged_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec all_live.steer.Pick)
  (i : Std.U64) (i1 : Std.U8) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.U16)
  (i5 : Std.Usize) (i6 : Std.U32) (a1 : Array (Std.U64 × Std.U64) 2#usize)
  (a2 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U64)
  (i10 : Std.Usize) (b : Bool) (a3 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v5 : alloc.vec.Vec (Array Std.U32 256#usize)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v6 : alloc.vec.Vec Std.U8) (v7 : alloc.vec.Vec Std.U64)
  (v8 : alloc.vec.Vec (Array Std.I32 256#usize)) (t1 : all_live.steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (a7 : Array Std.U64 64#usize)
  (all : alloc.vec.Vec Std.U8) (request : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec all_live.steer.Pick) × Std.U64 × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, v9, i11, request1) => coordinator.Session.flagged_loop.body v
      v1 a v2 i1 i2 i3 i4 i5 i6 a1 a2 e t i7 i8 i9 i10 b a3 v4 pk v5 a4 a5 a6
      v6 v7 v8 t1 s s1 a7 all iter1 v9 i11 request1)
    (iter, v3, i, request)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::flagged]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.flagged
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let r ← coordinator.Session.same self g
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len values
    let r1 ← coordinator.Session.ready self 3#u8 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← coordinator.silent values
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref self.signers
        let (all, false_bits) ← coordinator.common s values g.row.attempts
        let r3 ← coordinator.require false_bits
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i1 := alloc.vec.Vec.len all
          let (v, i2, request) ←
            coordinator.Session.flagged_loop { start := 0#usize, «end» := i1 }
              self.signers self.sum self.mu self.seeds self.picks self.passed
              g.row.form g.row.t g.row.n g.row.f g.row.family g.row.grid
              g.row.piece g.row.noise g.row.estimates g.row.test g.row.variance
              g.row.bits g.row.hidden g.row.attempts g.row.proved g.gid 
              g.pk g.key g.fraction g.salt g.head g.origin g.digests 
              g.holders g.low g.steer g.nonce g.pad g.trials all
              (alloc.vec.Vec.new Std.U8)
          let b ← alloc.vec.Vec.is_empty Global request
          if b
          then
            ok (core.result.Result.Ok none,
              { self with stage := 4#u8, picks := v, passed := i2 })
          else
            ok (core.result.Result.Ok (some request),
              { self with stage := 4#u8, picks := v, passed := i2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::responded]: loop body 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_wider.coordinator.Session.responded_loop.body
  (v : alloc.vec.Vec Std.U16) (v1 : alloc.vec.Vec all_live.steer.Pick)
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (found : Option (alloc.vec.Vec Std.U8)) (wide1 : Std.U16) (tried : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.vec.Vec Std.U8)) × Std.U16 × Std.U64) ((Option (alloc.vec.Vec
    Std.U8)) × Std.U16 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, wide1, tried))
  | some m =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        all_live.steer.Pick) v1 m
    let z ← all_live.steer.offset p.offset
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let (first, s2) ← coordinator.add_responses s values m s1
    let (z1, wide2) ←
      if wide1 = 0#u16
      then let z2 := deref_mut_back s2
           ok (z2, first)
      else let z2 := deref_mut_back s2
           ok (z2, wide1)
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z1)
    let s4 ← coordinator.less_fraction g p.c s3
    let b := core.option.Option.is_none found
    if b
    then
      let tried1 ← tried + 1#u64
      let z2 := deref_mut_back1 s4
      let s5 := alloc.vec.Vec.deref z2
      let found1 ← coordinator.combine g p s5
      ok (cont (iter1, found1, wide2, tried1))
    else ok (cont (iter1, found, wide2, tried))

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::responded]: loop 0:
    Source: 'rime-wider/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_wider.coordinator.Session.responded_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec all_live.steer.Pick) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8))
  (found : Option (alloc.vec.Vec Std.U8)) (wide1 : Std.U16) (tried : Std.U64) :
  Result ((Option (alloc.vec.Vec Std.U8)) × Std.U16 × Std.U64)
  := do
  loop
    (fun (iter1, found1, wide2, tried1) =>
      coordinator.Session.responded_loop.body v v1 g values iter1 found1 wide2
      tried1)
    (iter, found, wide1, tried)

/-- [rime_wider::coordinator::{rime_wider::coordinator::Session}::responded]:
    Source: 'rime-wider/src/coordinator.rs' -/
def _root_.rime_wider.coordinator.Session.responded
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let r ← coordinator.Session.same self g
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len values
    let r1 ← coordinator.Session.ready self 4#u8 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← coordinator.silent values
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref self.signers
        let i1 := alloc.vec.Vec.len self.picks
        let i2 ← params.RESPONSE
        let i3 ← i2 * i1
        let i4 ← coordinator.misfit s values i3
        let r3 ← coordinator.require i4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i5 := alloc.vec.Vec.len self.picks
          let (found, wide1, tried) ←
            coordinator.Session.responded_loop
              { start := 0#usize, «end» := i5 } self.signers self.picks g
              values none 0#u16 0#u64
          let r4 ← coordinator.require wide1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok found,
              { self with stage := 5#u8, tried })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
                residual
            ok (r5, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

end rime_wider
