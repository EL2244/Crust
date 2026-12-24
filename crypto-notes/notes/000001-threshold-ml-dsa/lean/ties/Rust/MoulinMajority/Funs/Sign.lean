-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Open
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::sign::image]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.image_loop.body
  (x : Slice moulin_core.field.Fq) (iter : core.ops.range.Range Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let i ← moulin_core.fips.LEN_L
    let i1 ← i + k
    let f1 ← Slice.index_usize x i1
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v1 k
    let v2 := index_mut_back f2
    let w1 := deref_mut_back v2
    ok (cont (iter1, w1))

/-- [moulin_majority::sign::image]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.image_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fq)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, w1) => sign.image_loop.body x iter1 w1)
    (iter, w)

/-- [moulin_majority::sign::image]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.image
  (key1 : moulin_core.fips.PublicKey) (x : Slice moulin_core.field.Fq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let m ← moulin_core.fips.PublicKey.impl.matrix key1
  let i ← moulin_core.fips.LEN_L
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fq) x { «end» := i }
  let w ← moulin_core.fips.Matrix.times m s
  let i1 ← moulin_core.fips.LEN_K
  sign.image_loop { start := 0#usize, «end» := i1 } x w

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::start]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.start
  (spent : sign.Spent) : Result (sign.Signing × (alloc.vec.Vec Std.U8)) := do
  let s ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
  let f ← wire.Field.echo spent.ch.group suite.SIGN_ECHO s
  let s1 ← channel.empty
  let p ← channel.single f s1
  let (first, ch) ← channel.Channel.send spent.ch p
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  ok
    ({
       ch,
       mu := spent.mu,
       live := spent.live,
       picks := (alloc.vec.Vec.new (Option moulin_core.pick.Pick)),
       own := s2
     }, first)

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::request]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Batch.request
  (self : sign.Batch) (numbers : Slice Std.U8) (message : Slice Std.U8)
  (kind : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.ch.session)
  let v ← committee.counted numbers
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, message ]))
  let s3 ← moulin_core.hash.encode s2
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s3
  let s4 := alloc.vec.Vec.deref v1
  let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
  let b ← core.slice.Slice.is_empty kind
  if b
  then ok request
  else
    let s5 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
    let s6 ← moulin_core.hash.encode s5
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s6
    let s7 := alloc.vec.Vec.deref v2
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s7

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::numbered]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Batch.numbered (self : sign.Batch) : Result Bool := do
  let i := alloc.vec.Vec.len self.attempts
  ok (i <= 256#usize)

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::spend]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Batch.spend_loop0.body
  (self : sign.Batch) (numbers : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (free : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (sign.Batch ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, free))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        numbers i
    let n ← lift (UScalar.cast .Usize i1)
    if free
    then
      if i = 1#usize
      then
        let i2 := alloc.vec.Vec.len self.attempts
        if n < i2
        then
          let o1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
              sign.Attempt)) self.attempts n
          let free1 := core.option.Option.is_some o1
          ok (cont (iter1, free1))
        else ok (cont (iter1, false))
      else
        let i2 ← i - 1#usize
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            numbers i2
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            numbers i
        if i3 < i4
        then
          let i5 := alloc.vec.Vec.len self.attempts
          if n < i5
          then
            let o1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (Option sign.Attempt)) self.attempts n
            let free1 := core.option.Option.is_some o1
            ok (cont (iter1, free1))
          else ok (cont (iter1, false))
        else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::spend]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Batch.spend_loop0
  (iter : core.ops.range.Range Std.Usize) (self : sign.Batch)
  (numbers : alloc.vec.Vec Std.U8) (free : Bool) :
  Result (sign.Batch × Bool)
  := do
  loop
    (fun (iter1, free1) => sign.Batch.spend_loop0.body self numbers iter1
      free1)
    (iter, free)

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::spend]: loop body 1:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Batch.spend_loop1.body
  (numbers : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Batch) (live : alloc.vec.Vec (Option sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Batch ×
    (alloc.vec.Vec (Option sign.Attempt))) (sign.Batch × (alloc.vec.Vec (Option
    sign.Attempt))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, live))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) self.attempts i2
    let (o2, o3) := core.option.Option.take o1
    let live1 ← alloc.vec.Vec.push live o2
    let v := index_mut_back o3
    ok (cont (iter1, { self with attempts := v }, live1))

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::spend]: loop 1:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Batch.spend_loop1
  (iter : core.ops.range.Range Std.Usize) (self : sign.Batch)
  (numbers : alloc.vec.Vec Std.U8) (live : alloc.vec.Vec (Option sign.Attempt))
  :
  Result (sign.Batch × (alloc.vec.Vec (Option sign.Attempt)))
  := do
  loop
    (fun (iter1, self1, live1) => sign.Batch.spend_loop1.body numbers iter1
      self1 live1)
    (iter, self, live)

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::spend]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Batch.spend
  (self : sign.Batch) (request : Slice Std.U8) (message : Slice Std.U8)
  (kind : Slice Std.U8) :
  Result ((core.result.Result sign.Spent Abort) × sign.Batch)
  := do
  let b ← core.slice.Slice.is_empty kind
  let i ← if b
          then ok 3#usize
          else ok 4#usize
  let o ← moulin_core.hash.spans request i
  let numbers ←
    match o with
    | none => ok (alloc.vec.Vec.new Std.U8)
    | some parts =>
      do
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) parts 1#usize
      let s1 ← moulin_core.hash.Span.of s request
      alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let i1 := alloc.vec.Vec.len numbers
  let b1 : Bool ←
    if i1 > 1#usize
    then
      do
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) numbers { start := 1#usize }
      let v ← sign.Batch.request self s message kind
      alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
        core.cmp.PartialEqU8 v request
    else ok false
  let r ← require b1 Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b2 ← core.slice.Slice.is_empty message
    let b3 : Bool ←
      if b2
      then ok true
      else do
           let i2 ← Slice.index_usize message 0#usize
           ok (i2 != 255#u8)
    let r1 ← require b3 Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b4 ← sign.Batch.numbered self
      let r2 ← require b4 Abort.Task
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i2 := alloc.vec.Vec.len numbers
        let (self1, free) ←
          sign.Batch.spend_loop0 { start := 1#usize, «end» := i2 } self numbers
            true
        let r3 ← require free Abort.Task
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i3 := alloc.vec.Vec.len numbers
          let (self2, live) ←
            sign.Batch.spend_loop1 { start := 1#usize, «end» := i3 } self1
              numbers (alloc.vec.Vec.new (Option sign.Attempt))
          let s := alloc.vec.Vec.deref numbers
          let ch ← channel.Channel.branch self2.ch s message kind
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) numbers { start := 1#usize }
          let numbers1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          let a ← moulin_core.fips.PublicKey.mu self2.key message
          ok (core.result.Result.Ok { ch, numbers := numbers1, live, mu := a },
            self2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              sign.Spent (core.convert.FromSame Abort) residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            sign.Spent (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          sign.Spent (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        sign.Spent (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::sign]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Batch.sign
  (self : sign.Batch) (request : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (sign.Signing × (alloc.vec.Vec Std.U8)) Abort) ×
    sign.Batch)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let (r, self1) ← sign.Batch.spend self request message s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← sign.Signing.start val
    ok (core.result.Result.Ok p, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sign.Signing × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, self1)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::live]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.impl.live (self : sign.Signing) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.live)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::belongs]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.belongs
  (self : sign.Signing) (batch : sign.Batch) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 batch.ch.session
      self.ch.session
  if b
  then ok (batch.ch.me = self.ch.me)
  else ok false

/-- [moulin_majority::sign::signature]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.signature_loop0.body
  (attempt : sign.Attempt) (opened : Slice moulin_core.field.Fq)
  (shift : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some k =>
    let f ← Slice.index_usize opened k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) attempt.public k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) shift
        k
    let f3 ← moulin_core.field.Fq.from_i64 i
    let f4 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f2 f3
    let x ← moulin_core.field.Fq.value f4
    let i1 ← lift (UScalar.hcast .I64 x)
    let i2 ← moulin_core.field.Q / 2#u32
    if x > i2
    then
      let i3 ← lift (UScalar.hcast .I64 moulin_core.field.Q)
      let i4 ← i1 - i3
      let z1 ← alloc.vec.Vec.push z i4
      ok (cont (iter1, z1))
    else
      let i3 ← i1 - 0#i64
      let z1 ← alloc.vec.Vec.push z i3
      ok (cont (iter1, z1))

/-- [moulin_majority::sign::signature]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.signature_loop0
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt)
  (opened : Slice moulin_core.field.Fq) (shift : alloc.vec.Vec Std.I64)
  (z : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, z1) => sign.signature_loop0.body attempt opened shift iter1
      z1)
    (iter, z)

/-- [moulin_majority::sign::signature]: loop body 1:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.signature_loop1.body
  (pick : moulin_core.pick.Pick) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (moulin_core.pick.Pick × (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, w1))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        pick.w1 k
    let i1 ← lift (UScalar.hcast .I64 i)
    let w11 ← alloc.vec.Vec.push w1 i1
    ok (cont (iter1, w11))

/-- [moulin_majority::sign::signature]: loop 1:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.signature_loop1
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (w1 : alloc.vec.Vec Std.I64) :
  Result (moulin_core.pick.Pick × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, w11) => sign.signature_loop1.body pick iter1 w11)
    (iter, w1)

/-- [moulin_majority::sign::signature]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.signature
  (batch : sign.Batch) (mu : Array Std.U8 64#usize)
  (pick : moulin_core.pick.Pick) (attempt : sign.Attempt)
  (opened : Slice moulin_core.field.Fq) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let shift ← moulin_core.pick.Pick.impl.offset pick
  let i ← moulin_core.fips.LEN_L
  let z ←
    sign.signature_loop0 { start := 0#usize, «end» := i } attempt opened shift
      (alloc.vec.Vec.new Std.I64)
  let i1 ← moulin_core.fips.LEN_K
  let (pick1, w1) ←
    sign.signature_loop1 { start := 0#usize, «end» := i1 } pick
      (alloc.vec.Vec.new Std.I64)
  let s := alloc.vec.Vec.deref z
  let s1 := alloc.vec.Vec.deref w1
  moulin_core.fips.PublicKey.signature batch.key mu pick1.ctilde s s1

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::signatures]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Signing.signatures_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Option sign.Attempt))
  (v1 : alloc.vec.Vec (Option moulin_core.pick.Pick)) (batch : sign.Batch)
  (opened : Slice moulin_core.field.Fq) (iter : core.ops.range.Range Std.Usize)
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signatures)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) v i
    let o2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        moulin_core.pick.Pick)) v1 i
    match o1 with
    | none => ok (cont (iter1, signatures))
    | some attempt =>
      match o2 with
      | none => ok (cont (iter1, signatures))
      | some pick =>
        let i1 ← moulin_core.fips.LEN_L
        let i2 ← i1 * i
        let i3 ← i + 1#usize
        let i4 ← moulin_core.fips.LEN_L
        let i5 ← i4 * i3
        let opened1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fq)
            opened { start := i2, «end» := i5 }
        let o3 ← sign.signature batch a pick attempt opened1
        match o3 with
        | none => ok (cont (iter1, signatures))
        | some signature =>
          let signatures1 ← alloc.vec.Vec.push signatures signature
          ok (cont (iter1, signatures1))

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::signatures]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Signing.signatures_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Option sign.Attempt))
  (v1 : alloc.vec.Vec (Option moulin_core.pick.Pick)) (batch : sign.Batch)
  (opened : Slice moulin_core.field.Fq)
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, signatures1) => sign.Signing.signatures_loop.body a v v1 batch
      opened iter1 signatures1)
    (iter, signatures)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::signatures]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.signatures
  (self : sign.Signing) (batch : sign.Batch)
  (opened : Slice moulin_core.field.Fq) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.live
  sign.Signing.signatures_loop { start := 0#usize, «end» := i } self.mu
    self.live self.picks batch opened (alloc.vec.Vec.new (alloc.vec.Vec
    Std.U8))

/-- [moulin_majority::sign::response]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.response_loop.body
  (attempt : sign.Attempt) (iter : core.ops.range.Range Std.Usize)
  (z : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) z
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) attempt.mask
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v1 k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v2 k
    let v3 := index_mut_back f2
    let z1 := deref_mut_back v3
    ok (cont (iter1, z1))

/-- [moulin_majority::sign::response]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.response_loop
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt)
  (z : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, z1) => sign.response_loop.body attempt iter1 z1)
    (iter, z)

/-- [moulin_majority::sign::response]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.response
  (batch : sign.Batch) (pick : moulin_core.pick.Pick) (attempt : sign.Attempt)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let c ← moulin_core.fips.Challenge.of pick.c
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) batch.s1
  let s := alloc.vec.Vec.deref v
  let v1 ← moulin_core.fips.Challenge.times c s
  let z ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
  let i ← moulin_core.fips.LEN_L
  sign.response_loop { start := 0#usize, «end» := i } attempt z

/-- [moulin_majority::sign::accept]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.accept_loop.body
  (attempt : sign.Attempt) (admitted : Array Bool 120#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let b ← Array.index_usize admitted j
    if b
    then
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) attempt.coin
      let i ← 1#usize + j
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v i
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum f
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [moulin_majority::sign::accept]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.accept_loop
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt)
  (admitted : Array Bool 120#usize) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => sign.accept_loop.body attempt admitted iter1 sum1)
    (iter, sum)

/-- [moulin_majority::sign::accept]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.accept
  (params : moulin_core.params.Params) (v : moulin_core.field.Fp)
  (attempt : sign.Attempt) :
  Result moulin_core.field.Fp
  := do
  let admitted ← moulin_core.statistic.admitted params v
  let s ← lift (Array.to_slice admitted)
  let i := Slice.len s
  sign.accept_loop { start := 0#usize, «end» := i } attempt admitted
    moulin_core.field.Fp.ZERO

/-- [moulin_majority::sign::statistic]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.statistic
  (batch : sign.Batch) (pick : moulin_core.pick.Pick) (attempt : sign.Attempt)
  :
  Result moulin_core.field.Fp
  := do
  let s := alloc.vec.Vec.deref batch.difference
  let factors ←
    moulin_core.statistic.factors_on moulin_core.statistic.Gram.Scaled
      batch.params pick.c pick.cc s
  let i ← moulin_core.statistic.GRAM
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) factors { «end» := i }
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) attempt.statistic
  let s2 := alloc.vec.Vec.deref v
  let f ← moulin_core.field.Fp.dot s1 s2
  let i1 ← moulin_core.statistic.GRAM
  let i2 ← moulin_core.statistic.MASKED_NOISE
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) factors { start := i1, «end» := i2 }
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) batch.gram
  let s4 := alloc.vec.Vec.deref v1
  let f1 ← moulin_core.field.Fp.dot s3 s4
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) attempt.coin
  let f3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v2 0#usize
  moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f3

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::points]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Signing.points_loop.body
  (c : channel.Channel) (v : alloc.vec.Vec (Option sign.Attempt))
  (v1 : alloc.vec.Vec (Option moulin_core.pick.Pick)) (batch : sign.Batch)
  (opened : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, q))
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) v i
    match o1 with
    | none => ok (cont (iter1, p, q))
    | some attempt =>
      if c.round = 2#usize
      then
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) attempt.mask
        let s := alloc.vec.Vec.deref v2
        let s1 ← sign.image batch.key s
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
        let s2 := alloc.vec.Vec.deref v3
        let q1 ←
          moulin_core.secret.SecretVec.extend_from_slice
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes q s2
        ok (cont (iter1, p, q1))
      else
        if c.round = 5#usize
        then
          let f ← Slice.index_usize opened i
          let f1 ← sign.accept batch.params f attempt
          let p1 ←
            moulin_core.secret.SecretVec.push
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p f1
          ok (cont (iter1, p1, q))
        else
          let o2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
              moulin_core.pick.Pick)) v1 i
          match o2 with
          | none => ok (cont (iter1, p, q))
          | some pick =>
            if c.round = 4#usize
            then
              let f ← sign.statistic batch pick attempt
              let p1 ←
                moulin_core.secret.SecretVec.push
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p f
              ok (cont (iter1, p1, q))
            else
              let s ← sign.response batch pick attempt
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s
              let s1 := alloc.vec.Vec.deref v2
              let q1 ←
                moulin_core.secret.SecretVec.extend_from_slice
                  moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes q s1
              ok (cont (iter1, p, q1))

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::points]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Signing.points_loop
  (iter : core.ops.range.Range Std.Usize) (c : channel.Channel)
  (v : alloc.vec.Vec (Option sign.Attempt))
  (v1 : alloc.vec.Vec (Option moulin_core.pick.Pick)) (batch : sign.Batch)
  (opened : Slice moulin_core.field.Fp)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  loop
    (fun (iter1, p1, q1) => sign.Signing.points_loop.body c v v1 batch opened
      iter1 p1 q1)
    (iter, p, q)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::points]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.points
  (self : sign.Signing) (batch : sign.Batch)
  (opened : Slice moulin_core.field.Fp) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let p ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let q ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let b ← channel.Channel.is_party self.ch
  let i ← if b
          then ok (alloc.vec.Vec.len self.live)
          else ok 0#usize
  sign.Signing.points_loop { start := 0#usize, «end» := i } self.ch self.live
    self.picks batch opened p q

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::keep]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Signing.keep_loop.body
  (marks : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Signing) (live : alloc.vec.Vec (Option sign.Attempt))
  (picks : alloc.vec.Vec (Option moulin_core.pick.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Signing ×
    (alloc.vec.Vec (Option sign.Attempt)) × (alloc.vec.Vec (Option
    moulin_core.pick.Pick))) (sign.Signing × (alloc.vec.Vec (Option
    sign.Attempt)) × (alloc.vec.Vec (Option moulin_core.pick.Pick))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, live, picks))
  | some i =>
    let b ← Slice.index_usize marks i
    if b
    then
      let (o1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          sign.Attempt)) self.live i
      let (o2, o3) := core.option.Option.take o1
      let live1 ← alloc.vec.Vec.push live o2
      let (o4, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          moulin_core.pick.Pick)) self.picks i
      let (o5, o6) := core.option.Option.take o4
      let picks1 ← alloc.vec.Vec.push picks o5
      let v := index_mut_back1 o6
      let v1 := index_mut_back o3
      ok (cont (iter1, { self with live := v1, picks := v }, live1, picks1))
    else ok (cont (iter1, self, live, picks))

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::keep]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Signing.keep_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Signing)
  (marks : Slice Bool) (live : alloc.vec.Vec (Option sign.Attempt))
  (picks : alloc.vec.Vec (Option moulin_core.pick.Pick)) :
  Result (sign.Signing × (alloc.vec.Vec (Option sign.Attempt)) × (alloc.vec.Vec
    (Option moulin_core.pick.Pick)))
  := do
  loop
    (fun (iter1, self1, live1, picks1) => sign.Signing.keep_loop.body marks
      iter1 self1 live1 picks1)
    (iter, self, live, picks)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::keep]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.keep
  (self : sign.Signing) (marks : Slice Bool) : Result sign.Signing := do
  let i := Slice.len marks
  let (self1, live, picks) ←
    sign.Signing.keep_loop { start := 0#usize, «end» := i } self marks
      (alloc.vec.Vec.new (Option sign.Attempt)) (alloc.vec.Vec.new (Option
      moulin_core.pick.Pick))
  ok { self1 with live, picks }

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::respond]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Signing.respond_loop.body
  (bits : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (marks : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) bits i
    let b ←
      moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
        moulin_core.field.Fp.ONE
    let marks1 ← alloc.vec.Vec.push marks b
    ok (cont (iter1, marks1))

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::respond]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Signing.respond_loop
  (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec moulin_core.field.Fp) (marks : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, marks1) => sign.Signing.respond_loop.body bits iter1 marks1)
    (iter, marks)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::respond]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.respond
  (self : sign.Signing) (batch : sign.Batch) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) × sign.Signing)
  := do
  let r ←
    open.listed moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.ch
      landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let marks ←
      sign.Signing.respond_loop { start := 0#usize, «end» := i } val
        (alloc.vec.Vec.new Bool)
    let s := alloc.vec.Vec.deref marks
    let self1 ← sign.Signing.keep self s
    let i1 := alloc.vec.Vec.len self1.live
    let i2 ← moulin_core.fips.LEN_L
    let i3 ← i2 * i1
    let v ← moulin_core.pack.Vector.values_q i3
    let v1 ← group.Group.olds self1.ch.group
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let field ← wire.Field.plain self1.ch.group wire.Route.Tell s1 s2
    let s3 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
    let (_, s4) ← sign.Signing.points self1 batch s3
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
    let s5 := alloc.vec.Vec.deref v2
    let s6 ← channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s5
    let p ← channel.single field s6
    ok (core.result.Result.Ok p, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::symbols]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.symbols
  (self : sign.Signing) (landed : wire.Landed) :
  Result (core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort)
  := do
  let i := alloc.vec.Vec.len self.live
  let i1 ← moulin_core.fips.LEN_K
  let i2 ← i1 * i
  let form ←
    open.symbol_form moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      self.ch.group i2
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.own
  let s := alloc.vec.Vec.deref v
  let r ←
    open.own_symbols moulin_core.field.Fq.Insts.Moulin_coreFieldScalar 
      self.ch landed s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      lift (Array.to_slice
        (Array.make 8#usize [
          119#u8, 32#u8, 108#u8, 105#u8, 115#u8, 116#u8, 101#u8, 100#u8
          ]))
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ form ]))
    let f ← wire.Field.echo self.ch.group s1 s2
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) val
    let s3 := alloc.vec.Vec.deref v1
    let s4 ← channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3
    let p ← channel.single f s4
    ok (core.result.Result.Ok p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
      (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual

/-- [moulin_majority::sign::challenge]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.challenge_loop.body
  (attempt : sign.Attempt) (opened : Slice moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize) (phases : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phases)
  | some k =>
    let f ← Slice.index_usize opened k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) attempt.image k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let i ← moulin_core.lift.phase f2
    let phases1 ← alloc.vec.Vec.push phases i
    ok (cont (iter1, phases1))

/-- [moulin_majority::sign::challenge]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.challenge_loop
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt)
  (opened : Slice moulin_core.field.Fq) (phases : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, phases1) => sign.challenge_loop.body attempt opened iter1
      phases1)
    (iter, phases)

/-- [moulin_majority::sign::challenge]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.challenge
  (batch : sign.Batch) (mu : Array Std.U8 64#usize) (attempt : sign.Attempt)
  (opened : Slice moulin_core.field.Fq) :
  Result (Option moulin_core.pick.Pick)
  := do
  let i ← moulin_core.fips.LEN_K
  let phases := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← moulin_core.fips.LEN_K
  let phases1 ←
    sign.challenge_loop { start := 0#usize, «end» := i1 } attempt opened phases
  let s := alloc.vec.Vec.deref phases1
  moulin_core.pick.pick batch.table batch.params.margin mu s

/-- [moulin_majority::sign::boxed]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.boxed
  (pick : Option moulin_core.pick.Pick) :
  Result (Option moulin_core.pick.Pick)
  := do
  match pick with
  | none => ok none
  | some _ => ok pick

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::pick]: loop body 1:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Signing.pick_loop0_loop0.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  («name» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «name»)
  | some k =>
    let i ← Array.index_usize a k
    let i1 ← i + 3#i64
    let i2 ← lift (IScalar.hcast .U8 i1)
    let i3 ← i2 % 3#u8
    let name1 ← alloc.vec.Vec.push «name» i3
    ok (cont (iter1, name1))

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::pick]: loop 1:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Signing.pick_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («name» : alloc.vec.Vec Std.U8)
  (a : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, name1) => sign.Signing.pick_loop0_loop0.body a iter1 name1)
    (iter, «name»)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::pick]: loop body 2:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Signing.pick_loop0_loop1.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  («name» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «name»)
  | some k =>
    let i ← Array.index_usize a k
    let i1 ← i + 3#i64
    let i2 ← lift (IScalar.hcast .U8 i1)
    let i3 ← i2 % 3#u8
    let name1 ← alloc.vec.Vec.push «name» i3
    ok (cont (iter1, name1))

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::pick]: loop 2:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Signing.pick_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) («name» : alloc.vec.Vec Std.U8)
  (a : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, name1) => sign.Signing.pick_loop0_loop1.body a iter1 name1)
    (iter, «name»)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::pick]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Signing.pick_loop0.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Option sign.Attempt))
  (batch : sign.Batch) (w : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Option moulin_core.pick.Pick))
  (marks : alloc.vec.Vec Bool) («name» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option moulin_core.pick.Pick)) × (alloc.vec.Vec Bool) × (alloc.vec.Vec
    Std.U8)) ((alloc.vec.Vec (Option moulin_core.pick.Pick)) × (alloc.vec.Vec
    Bool) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, marks, «name»))
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) v i
    match o1 with
    | none =>
      let v2 ← alloc.vec.Vec.push v1 none
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          moulin_core.pick.Pick)) v2 i
      let b := core.option.Option.is_some o2
      let marks1 ← alloc.vec.Vec.push marks b
      let o3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          moulin_core.pick.Pick)) v2 i
      match o3 with
      | none => ok (cont (iter1, v2, marks1, «name»))
      | some pick =>
        let s ← lift (Array.to_slice pick.c)
        let i1 := Slice.len s
        let name1 ←
          sign.Signing.pick_loop0_loop0 { start := 0#usize, «end» := i1 }
            «name» pick.c
        ok (cont (iter1, v2, marks1, name1))
    | some attempt =>
      let i1 ← moulin_core.fips.LEN_K
      let i2 ← i1 * i
      let i3 ← i + 1#usize
      let i4 ← moulin_core.fips.LEN_K
      let i5 ← i4 * i3
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fq) w { start := i2, «end» := i5 }
      let o2 ← sign.challenge batch a attempt s
      let o3 ← sign.boxed o2
      let v2 ← alloc.vec.Vec.push v1 o3
      let o4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          moulin_core.pick.Pick)) v2 i
      let b := core.option.Option.is_some o4
      let marks1 ← alloc.vec.Vec.push marks b
      let o5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          moulin_core.pick.Pick)) v2 i
      match o5 with
      | none => ok (cont (iter1, v2, marks1, «name»))
      | some pick =>
        let s1 ← lift (Array.to_slice pick.c)
        let i6 := Slice.len s1
        let name1 ←
          sign.Signing.pick_loop0_loop1 { start := 0#usize, «end» := i6 }
            «name» pick.c
        ok (cont (iter1, v2, marks1, name1))

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::pick]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Signing.pick_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Option sign.Attempt))
  (v1 : alloc.vec.Vec (Option moulin_core.pick.Pick)) (batch : sign.Batch)
  (w : alloc.vec.Vec moulin_core.field.Fq) (marks : alloc.vec.Vec Bool)
  («name» : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (Option moulin_core.pick.Pick)) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v2, marks1, name1) => sign.Signing.pick_loop0.body a v batch w
      iter1 v2 marks1 name1)
    (iter, v1, marks, «name»)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::pick]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.pick
  (self : sign.Signing) (batch : sign.Batch) (landed : wire.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × sign.Signing)
  := do
  let i := alloc.vec.Vec.len self.live
  let i1 ← moulin_core.fips.LEN_K
  let i2 ← i1 * i
  let r ←
    open.gathered moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self.ch
      landed i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice (Array.make 2#usize [ 103#u8, 118#u8 ]))
    let «name» ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i3 := alloc.vec.Vec.len self.live
    let (v, marks, name1) ←
      sign.Signing.pick_loop0 { start := 0#usize, «end» := i3 } self.mu
        self.live self.picks batch val (alloc.vec.Vec.new Bool) «name»
    let s1 := alloc.vec.Vec.deref marks
    let self1 ← sign.Signing.keep { self with picks := v } s1
    ok (core.result.Result.Ok name1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::round]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.round
  (self : sign.Signing) (batch : sign.Batch) (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step Unit) Abort) × sign.Signing)
  := do
  let b ← sign.Signing.belongs self batch
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, c) ← channel.Channel.take self.ch incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match c.round.val with
      | 2 =>
        let s ← lift (Array.to_slice (Array.make 1#usize [ 119#u8 ]))
        let s1 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
        let (_, s2) ← sign.Signing.points { self with ch := c } batch s1
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
        let s3 := alloc.vec.Vec.deref v
        let i := alloc.vec.Vec.len self.live
        let i1 ← moulin_core.fips.LEN_K
        let i2 ← i1 * i
        let (message, own) ←
          open.spread moulin_core.field.Fq.Insts.Moulin_coreFieldScalar c s s3
            i2
        let b1 ← alloc.vec.Vec.is_empty Global self.live
        if b1
        then
          ok (core.result.Result.Ok (Step.Done () (alloc.vec.Vec.new Std.U8)),
            { self with ch := c, own })
        else
          let (bytes, c1) ← channel.Channel.send c message
          if c1.round < 6#usize
          then
            ok (core.result.Result.Ok (Step.Send bytes),
              { self with ch := c1, own })
          else
            let b2 ← channel.Channel.is_party c1
            if b2
            then
              let c2 ← channel.Channel.close c1
              let s4 ← lift (Array.to_slice (Std.Array.empty Bool))
              let self1 ← sign.Signing.keep { self with ch := c2, own } s4
              ok (core.result.Result.Ok (Step.Done () bytes), self1)
            else
              ok (core.result.Result.Ok (Step.Done () bytes),
                { self with ch := c1, own })
      | 3 =>
        let r2 ← sign.Signing.symbols { self with ch := c } val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b1 ← alloc.vec.Vec.is_empty Global self.live
          if b1
          then
            ok (core.result.Result.Ok (Step.Done () (alloc.vec.Vec.new
              Std.U8)), { self with ch := c })
          else
            let (bytes, c1) ← channel.Channel.send c val1
            if c1.round < 6#usize
            then
              ok (core.result.Result.Ok (Step.Send bytes),
                { self with ch := c1 })
            else
              let b2 ← channel.Channel.is_party c1
              if b2
              then
                let c2 ← channel.Channel.close c1
                let s ← lift (Array.to_slice (Std.Array.empty Bool))
                let self1 ← sign.Signing.keep { self with ch := c2 } s
                ok (core.result.Result.Ok (Step.Done () bytes), self1)
              else
                ok (core.result.Result.Ok (Step.Done () bytes),
                  { self with ch := c1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Step Unit) (core.convert.FromSame Abort) residual
          ok (r3, { self with ch := c })
      | 4 =>
        let (r2, self1) ← sign.Signing.pick { self with ch := c } batch val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s := alloc.vec.Vec.deref val1
          let s1 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
          let (s2, _) ← sign.Signing.points self1 batch s1
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
          let s3 := alloc.vec.Vec.deref v
          let i := alloc.vec.Vec.len self1.live
          let message ←
            open.list moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
              self1.ch s s3 i
          let b1 ← alloc.vec.Vec.is_empty Global self1.live
          if b1
          then
            ok (core.result.Result.Ok (Step.Done () (alloc.vec.Vec.new
              Std.U8)), self1)
          else
            let (bytes, c1) ← channel.Channel.send self1.ch message
            if c1.round < 6#usize
            then
              ok (core.result.Result.Ok (Step.Send bytes),
                { self1 with ch := c1 })
            else
              let b2 ← channel.Channel.is_party c1
              if b2
              then
                let c2 ← channel.Channel.close c1
                let s4 ← lift (Array.to_slice (Std.Array.empty Bool))
                let self2 ← sign.Signing.keep { self1 with ch := c2 } s4
                ok (core.result.Result.Ok (Step.Done () bytes), self2)
              else
                ok (core.result.Result.Ok (Step.Done () bytes),
                  { self1 with ch := c1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Step Unit) (core.convert.FromSame Abort) residual
          ok (r3, self1)
      | 5 =>
        let s ←
          lift (Array.to_slice (Array.make 3#usize [ 97#u8, 99#u8, 99#u8 ]))
        let r2 ←
          open.listed moulin_core.field.Fp.Insts.Moulin_coreFieldScalar c val
            0#usize
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s1 := alloc.vec.Vec.deref val1
          let (s2, _) ← sign.Signing.points { self with ch := c } batch s1
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
          let s3 := alloc.vec.Vec.deref v
          let i := alloc.vec.Vec.len self.live
          let message ←
            open.list moulin_core.field.Fp.Insts.Moulin_coreFieldScalar c s s3
              i
          let b1 ← alloc.vec.Vec.is_empty Global self.live
          if b1
          then
            ok (core.result.Result.Ok (Step.Done () (alloc.vec.Vec.new
              Std.U8)), { self with ch := c })
          else
            let (bytes, c1) ← channel.Channel.send c message
            if c1.round < 6#usize
            then
              ok (core.result.Result.Ok (Step.Send bytes),
                { self with ch := c1 })
            else
              let b2 ← channel.Channel.is_party c1
              if b2
              then
                let c2 ← channel.Channel.close c1
                let s4 ← lift (Array.to_slice (Std.Array.empty Bool))
                let self1 ← sign.Signing.keep { self with ch := c2 } s4
                ok (core.result.Result.Ok (Step.Done () bytes), self1)
              else
                ok (core.result.Result.Ok (Step.Done () bytes),
                  { self with ch := c1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Step Unit) (core.convert.FromSame Abort) residual
          ok (r3, { self with ch := c })
      | _ =>
        let (r2, self1) ← sign.Signing.respond { self with ch := c } batch val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b1 ← alloc.vec.Vec.is_empty Global self1.live
          if b1
          then
            ok (core.result.Result.Ok (Step.Done () (alloc.vec.Vec.new
              Std.U8)), self1)
          else
            let (bytes, c1) ← channel.Channel.send self1.ch val1
            if c1.round < 6#usize
            then
              ok (core.result.Result.Ok (Step.Send bytes),
                { self1 with ch := c1 })
            else
              let b2 ← channel.Channel.is_party c1
              if b2
              then
                let c2 ← channel.Channel.close c1
                let s ← lift (Array.to_slice (Std.Array.empty Bool))
                let self2 ← sign.Signing.keep { self1 with ch := c2 } s
                ok (core.result.Result.Ok (Step.Done () bytes), self2)
              else
                ok (core.result.Result.Ok (Step.Done () bytes),
                  { self1 with ch := c1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Step Unit) (core.convert.FromSame Abort) residual
          ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step Unit) (core.convert.FromSame Abort) residual
      ok (r2, { self with ch := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step Unit) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::left]: loop body 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sign.Batch.left_loop.body
  (v : alloc.vec.Vec (Option sign.Attempt))
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) v i
    let b := core.option.Option.is_some o1
    if b
    then
      let i1 ← lift (UScalar.cast .U8 i)
      let left1 ← alloc.vec.Vec.push left i1
      ok (cont (iter1, left1))
    else ok (cont (iter1, left))

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::left]: loop 0:
    Source: 'moulin/majority/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_majority.sign.Batch.left_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option sign.Attempt)) (left : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, left1) => sign.Batch.left_loop.body v iter1 left1)
    (iter, left)

/-- [moulin_majority::sign::{moulin_majority::sign::Batch}::left]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Batch.left (self : sign.Batch) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.attempts
  sign.Batch.left_loop { start := 0#usize, «end» := i } self.attempts
    (alloc.vec.Vec.new Std.U8)

end moulin_majority
