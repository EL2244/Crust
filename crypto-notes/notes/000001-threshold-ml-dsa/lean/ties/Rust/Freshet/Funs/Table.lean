-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.CoreSrcSliceCmp
import Rust.Freshet.Funs.Label
import Rust.Freshet.Funs.Setting
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::table::{freshet::table::Terms}::encode]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Terms.encode
  (self : table.Terms) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.note
  let i1 ← lift (UScalar.cast .U8 i)
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) i1
  let s := alloc.vec.Vec.deref self.note
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a ← lift (core.num.U64.to_be_bytes self.first)
  let s1 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i2 ← lift (UScalar.cast .U32 self.views)
  let a1 ← lift (core.num.U32.to_be_bytes i2)
  let s2 ← lift (Array.to_slice a1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let i3 ← lift (UScalar.cast .U16 self.span)
  let a2 ← lift (core.num.U16.to_be_bytes i3)
  let s3 ← lift (Array.to_slice a2)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let s4 := alloc.vec.Vec.deref self.keys
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s4

/-- [freshet::table::{freshet::table::Terms}::expand]: loop body 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop_body]
def _root_.freshet.table.Terms.expand_loop.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec mldsa.verify.PublicKey) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.verify.PublicKey) × Bool) ((alloc.vec.Vec mldsa.verify.PublicKey) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some k =>
    let i ← nilas.suite.PK_LEN * k
    let i1 ← k + 1#usize
    let i2 ← nilas.suite.PK_LEN * i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i, «end» := i2 }
    let o1 ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some key =>
      let out1 ← alloc.vec.Vec.push out key
      ok (cont (iter1, out1, good))

/-- [freshet::table::{freshet::table::Terms}::expand]: loop 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop]
def _root_.freshet.table.Terms.expand_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec mldsa.verify.PublicKey) (good : Bool) :
  Result ((alloc.vec.Vec mldsa.verify.PublicKey) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => table.Terms.expand_loop.body v iter1 out1
      good1)
    (iter, out, good)

/-- [freshet::table::{freshet::table::Terms}::expand]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Terms.expand
  (self : table.Terms) :
  Result (core.result.Result (alloc.vec.Vec mldsa.verify.PublicKey) Abort)
  := do
  let i := alloc.vec.Vec.len self.keys
  let i1 ← i / nilas.suite.PK_LEN
  let (out, good) ←
    table.Terms.expand_loop { start := 0#usize, «end» := i1 } self.keys
      (alloc.vec.Vec.new mldsa.verify.PublicKey) true
  if good
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [freshet::table::{freshet::table::Terms}::count]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Terms.count
  (setting1 : setting.Setting) (first : Std.U64) (views : Std.Usize)
  (span : Std.Usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  if views = 0#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    if span = 0#usize
    then ok (core.result.Result.Err Abort.Malformed)
    else
      if span > setting1.span
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i ← 16#usize * span
        if views > i
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i1 ← lift (UScalar.cast .U64 views)
          let i2 ← core.num.U64.MAX - i1
          if first > i2
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let i3 ← views + span
            let i4 ← i3 - 1#usize
            let i5 ← i4 / span
            ok (core.result.Result.Ok i5)

/-- [freshet::table::number]: loop body 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop_body]
def _root_.freshet.table.number_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← x <<< 8#i32
    let i2 ← «at» + i
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let x1 ← lift (i1 ||| i4)
    ok (cont (iter1, x1))

/-- [freshet::table::number]: loop 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop]
def _root_.freshet.table.number_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => table.number_loop.body bytes «at» iter1 x1)
    (iter, x)

/-- [freshet::table::number]:
    Source: 'freshet/src/table.rs' -/
@[reducible]
def _root_.freshet.table.number
  (bytes : Slice Std.U8) («at» : Std.Usize) (len : Std.Usize) :
  Result Std.U64
  := do
  table.number_loop { start := 0#usize, «end» := len } bytes «at» 0#u64

/-- [freshet::table::{freshet::table::Terms}::decode]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Terms.decode
  (setting1 : setting.Setting) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result (table.Terms × Std.Usize) Abort)
  := do
  let i := Slice.len bytes
  if i <= «at»
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize bytes «at»
    if i1 = 0#u8
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 := Slice.len bytes
      let i3 ← i2 - «at»
      let i4 ← Slice.index_usize bytes «at»
      let i5 ← lift (UScalar.cast .Usize i4)
      let i6 ← 15#usize + i5
      if i3 < i6
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i7 ← «at» + 1#usize
        let i8 ← Slice.index_usize bytes «at»
        let i9 ← lift (UScalar.cast .Usize i8)
        let «from» ← i7 + i9
        let first ← table.number bytes «from» 8#usize
        let i10 ← «from» + 8#usize
        let i11 ← table.number bytes i10 4#usize
        let views ← lift (UScalar.cast .Usize i11)
        let i12 ← «from» + 12#usize
        let i13 ← table.number bytes i12 2#usize
        let span ← lift (UScalar.cast .Usize i13)
        let i14 ← «from» + 14#usize
        let r ← table.Terms.count setting1 first views span
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i15 ← nilas.suite.PK_LEN * val
          let «end» ← i14 + i15
          let i16 := Slice.len bytes
          if «end» > i16
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let i17 ← «at» + 1#usize
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := i17, «end» := «from» }
            let note ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            let i18 ← «from» + 14#usize
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := i18, «end» }
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
            ok (core.result.Result.Ok ({ note, first, views, span, keys := v },
              «end»))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (table.Terms × Std.Usize) (core.convert.FromSame Abort) residual

/-- [freshet::table::{freshet::table::Terms}::view_of]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Terms.view_of
  (self : table.Terms) (message : Slice Std.U8) :
  Result (core.result.Result Std.U64 Abort)
  := do
  let i := alloc.vec.Vec.len self.note
  let «end» ← 9#usize + i
  let i1 := Slice.len message
  if i1 < «end»
  then ok (core.result.Result.Err Abort.Message)
  else
    let i2 ← Slice.index_usize message 8#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 := alloc.vec.Vec.len self.note
    if i3 != i4
    then ok (core.result.Result.Err Abort.Message)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := 9#usize, «end» }
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          self.note ()
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1
      if b
      then ok (core.result.Result.Err Abort.Message)
      else
        let i5 ← table.number message 0#usize 8#usize
        ok (core.result.Result.Ok i5)

/-- [freshet::table::{freshet::table::Terms}::place]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Terms.place
  (self : table.Terms) (view : Std.U64) :
  Result (core.result.Result Std.Usize Abort)
  := do
  if view < self.first
  then ok (core.result.Result.Err Abort.View)
  else
    let i ← view - self.first
    let i1 ← lift (UScalar.cast .U64 self.views)
    if i >= i1
    then ok (core.result.Result.Err Abort.View)
    else
      let i2 ← view - self.first
      let i3 ← lift (UScalar.cast .Usize i2)
      ok (core.result.Result.Ok i3)

/-- [freshet::table::ENTRY_LEN]
    Source: 'freshet/src/table.rs' -/
@[global_simps, irreducible]
def _root_.freshet.table.ENTRY_LEN : Result Std.Usize := do
  let i ← 4#usize + 2#usize
  i + 768#usize

/-- [freshet::table::{freshet::table::Table}::nonce]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Table.nonce
  (self : table.Table) (place : Std.Usize) : Result Std.U32 := do
  let s := alloc.vec.Vec.deref self.bytes
  let i ← table.ENTRY_LEN
  let i1 ← i * place
  let i2 ← self.entries + i1
  let i3 ← table.number s i2 4#usize
  ok (UScalar.cast .U32 i3)

/-- [freshet::table::{freshet::table::Table}::entry]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Table.entry
  (self : table.Table) (place : Std.Usize) : Result table.Entry := do
  let i ← table.ENTRY_LEN
  let i1 ← i * place
  let «at» ← self.entries + i1
  let s := alloc.vec.Vec.deref self.bytes
  let i2 ← «at» + 4#usize
  let i3 ← table.number s i2 2#usize
  let shift ← lift (UScalar.cast .U16 i3)
  let i4 ← table.Table.nonce self place
  let s1 := alloc.vec.Vec.deref self.bytes
  let i5 ← «at» + 6#usize
  let a ← nilas.vector.get_vector s1 i5 4#u32
  ok { nonce := i4, shift, w1 := a }

/-- [freshet::table::NONE]
    Source: 'freshet/src/table.rs' -/
@[global_simps, irreducible] def _root_.freshet.table.NONE : Std.U32 := core.num.U32.MAX

/-- [freshet::table::{freshet::table::Table}::place]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Table.place
  (self : table.Table) (view : Std.U64) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let r ← table.Terms.place self.terms view
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← table.Table.nonce self val
    if i = table.NONE
    then ok (core.result.Result.Err Abort.View)
    else ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame Abort) residual

/-- [freshet::table::{freshet::table::Entry}::put]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Entry.put
  (self : table.Entry) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U32.to_be_bytes self.nonce)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a1 ← lift (core.num.U16.to_be_bytes self.shift)
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice self.w1)
  nilas.vector.put_polys out2 s2 nilas.suite.K 4#u32

/-- [freshet::table::{freshet::table::Entry}::put_none]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Entry.put_none
  (out : alloc.vec.Vec Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let a ← lift (core.num.U32.to_be_bytes table.NONE)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a1 := Array.repeat 770#usize 0#u8
  let s1 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [freshet::table::extension]: loop body 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop_body]
def _root_.freshet.table.extension_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (base : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i8 := Slice.len base
    if next < i8
    then
      let i9 ← Slice.index_usize base next
      let i10 ← lift (UScalar.cast .U32 x)
      if i9 = i10
      then
        let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U32)
        let next1 ← next + 1#usize
        ok (cont (iter1, out1, next1))
      else
        let i11 ← lift (UScalar.cast .U32 x)
        let v1 ←
          setting.Setting.weights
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
            } base i11
        let out1 ← alloc.vec.Vec.push out v1
        ok (cont (iter1, out1, next))
    else
      let i9 ← lift (UScalar.cast .U32 x)
      let v1 ←
        setting.Setting.weights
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
          } base i9
      let out1 ← alloc.vec.Vec.push out v1
      ok (cont (iter1, out1, next))

/-- [freshet::table::extension]: loop 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop]
def _root_.freshet.table.extension_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (base : Slice Std.U32)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1, next1) => table.extension_loop.body i i1 i2 i3 i4 i5 i6
      i7 a v base iter1 out1 next1)
    (iter, out, next)

/-- [freshet::table::extension]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.extension
  (setting1 : setting.Setting) (base : Slice Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i ← setting1.n + 1#usize
  table.extension_loop { start := 0#usize, «end» := i } setting1.n setting1.f
    setting1.t setting1.slots setting1.degree setting1.groups setting1.bits
    setting1.span setting1.nonce_second setting1.inverses base
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)) 0#usize

/-- [freshet::table::SHIFTS]
    Source: 'freshet/src/table.rs' -/
@[global_simps, irreducible] def _root_.freshet.table.SHIFTS : Std.U16 := 8192#u16

/-- [freshet::table::entries_fit]: loop body 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop_body]
def _root_.freshet.table.entries_fit_loop.body
  (i : Std.Usize) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (least : Std.U64) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some v =>
    let i1 ← table.ENTRY_LEN
    let i2 ← i1 * v
    let nonce ← table.number bytes i2 4#usize
    let i3 ← lift (UScalar.cast .U64 table.NONE)
    if nonce != i3
    then
      let (good1, iter2) ←
        if nonce < least
        then ok (false, iter1)
        else
          do
          let i4 ← lift (UScalar.cast .Usize nonce)
          let i5 ← i4 / i
          let i6 ← v / i
          if i5 != i6
          then ok (false, iter1)
          else
            let i7 ← table.ENTRY_LEN
            let i8 ← i7 * v
            let i9 ← i8 + 4#usize
            let i10 ← table.number bytes i9 2#usize
            let i11 ← lift (UScalar.cast .U64 table.SHIFTS)
            let b ← if i10 >= i11
                    then ok false
                    else ok good
            ok (b, iter1)
      let least1 ← nonce + 1#u64
      ok (cont (iter2, least1, good1))
    else ok (cont (iter1, least, good))

/-- [freshet::table::entries_fit]: loop 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop]
def _root_.freshet.table.entries_fit_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (bytes : Slice Std.U8) (least : Std.U64) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, least1, good1) => table.entries_fit_loop.body i bytes iter1
      least1 good1)
    (iter, least, good)

/-- [freshet::table::entries_fit]:
    Source: 'freshet/src/table.rs' -/
@[reducible]
def _root_.freshet.table.entries_fit
  (terms : table.Terms) (bytes : Slice Std.U8) : Result Bool := do
  table.entries_fit_loop { start := 0#usize, «end» := terms.views } terms.span
    bytes 0#u64 true

/-- [freshet::table::read_base]: loop body 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop_body]
def _root_.freshet.table.read_base_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (setting1 : setting.Setting) (base : alloc.vec.Vec Std.U32) (last : Std.U8)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setting.Setting ×
    (alloc.vec.Vec Std.U32) × Std.U8 × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (base, good))
  | some j =>
    let i ← Slice.index_usize bytes j
    let (setting2, good1, iter2) ←
      if i <= last
      then ok (setting1, false, iter1)
      else
        do
        let i1 ← Slice.index_usize bytes j
        let i2 ← lift (UScalar.cast .Usize i1)
        let b ← if i2 > setting1.n
                then ok false
                else ok good
        ok (setting1, b, iter1)
    let last1 ← Slice.index_usize bytes j
    let i1 ← lift (UScalar.cast .U32 last1)
    let base1 ← alloc.vec.Vec.push base i1
    ok (cont (iter2, setting2, base1, last1, good1))

/-- [freshet::table::read_base]: loop 0:
    Source: 'freshet/src/table.rs' -/
@[rust_loop]
def _root_.freshet.table.read_base_loop
  (iter : core.ops.range.Range Std.Usize) (setting1 : setting.Setting)
  (bytes : Slice Std.U8) (base : alloc.vec.Vec Std.U32) (last : Std.U8)
  (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, setting2, base1, last1, good1) => table.read_base_loop.body
      bytes iter1 setting2 base1 last1 good1)
    (iter, setting1, base, last, good)

/-- [freshet::table::read_base]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.read_base
  (setting1 : setting.Setting) (bytes : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let i := Slice.len bytes
  let (base, good) ←
    table.read_base_loop { start := 0#usize, «end» := i } setting1 bytes
      (alloc.vec.Vec.new Std.U32) 0#u8 true
  if good
  then ok (core.result.Result.Ok base)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [freshet::table::{freshet::table::Table}::decode]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Table.decode
  (setting1 : setting.Setting) (bytes : Slice Std.U8) :
  Result (core.result.Result table.Table Abort)
  := do
  let r ← table.Terms.decode setting1 bytes 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (terms, «at») := val
    let entries ← «at» + setting1.t
    let i := Slice.len bytes
    let i1 ← table.ENTRY_LEN
    let i2 ← i1 * terms.views
    let i3 ← entries + i2
    if i != i3
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» := entries }
      let r1 ← table.read_base setting1 s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
            { start := entries }
        let b ← table.entries_fit terms s1
        if b
        then
          let r2 ← table.Terms.expand terms
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s2 := alloc.vec.Vec.deref val1
            let extend ← table.extension setting1 s2
            let tab ← label.table setting1.n bytes
            let s3 ← setting.Setting.Insts.CoreCloneClone.clone setting1
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
            ok (core.result.Result.Ok
              {
                setting := s3,
                tab,
                terms,
                base := val1,
                keys := val2,
                extend,
                bytes := v,
                entries
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              table.Table (core.convert.FromSame Abort) residual
        else ok (core.result.Result.Err Abort.Nonces)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          table.Table (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      table.Table (core.convert.FromSame Abort) residual

/-- [freshet::table::{freshet::table::Table}::encode]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Table.encode
  (plan : Array Std.U8 64#usize) (terms : table.Terms) (base : Slice Std.U8)
  (entries : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice plan)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let v ← table.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 base
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 entries

/-- [freshet::table::{impl core::clone::Clone for freshet::table::Terms}::clone]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Terms.Insts.CoreCloneClone.clone
  (self : table.Terms) : Result table.Terms := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.note
  let i ← lift (core.clone.impls.CloneU64.clone self.first)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.views)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.span)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.keys
  ok { note := v, first := i, views := i1, span := i2, keys := v1 }

/-- Trait implementation: [freshet::table::{impl core::clone::Clone for freshet::table::Terms}]
    Source: 'freshet/src/table.rs' -/
@[reducible]
def _root_.freshet.table.Terms.Insts.CoreCloneClone : core.clone.Clone table.Terms := {
  clone := table.Terms.Insts.CoreCloneClone.clone
}

/-- [freshet::table::{freshet::table::Table}::bytes]:
    Source: 'freshet/src/table.rs' -/
def _root_.freshet.table.Table.impl.bytes (self : table.Table) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.bytes)

end freshet
