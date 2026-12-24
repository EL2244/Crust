-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
import Rust.GlazeJoinedKeys.Funs.CoreSrcArrayEquality
import Rust.GlazeJoinedKeys.Funs.Grid
import Rust.GlazeJoinedKeys.Funs.Rows
import Rust.GlazeJoinedKeys.Funs.Wire
import Rust.GlazeJoinedKeys.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::keys::within]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.within_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (low : Std.I64) (high : Std.I64)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let a ← Slice.index_usize x j
    let i1 ← Array.index_usize a i
    let b : Bool ←
      if low <= i1
      then
        do
        let a1 ← Slice.index_usize x j
        let i2 ← Array.index_usize a1 i
        ok (i2 <= high)
      else ok false
    ok (cont (iter1, ok1 && b))

/-- [glaze_joined::keys::within]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.within_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (low : Std.I64) (high : Std.I64) (ok1 : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keys.within_loop0_loop0.body x low high j iter1 ok2)
    (iter, ok1)

/-- [glaze_joined::keys::within]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.within_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (low : Std.I64) (high : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let ok2 ←
      keys.within_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N } x low
        high ok1 j
    ok (cont (iter1, ok2))

/-- [glaze_joined::keys::within]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.within_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (low : Std.I64) (high : Std.I64) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keys.within_loop0.body x low high iter1 ok2)
    (iter, ok1)

/-- [glaze_joined::keys::within]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.within
  (x : Slice (Array Std.I64 256#usize)) (count : Std.Usize) (low : Std.I64)
  (high : Std.I64) :
  Result Bool
  := do
  let i := Slice.len x
  let i1 := Slice.len x
  keys.within_loop0 { start := 0#usize, «end» := i1 } x low high (i = count)

/-- [glaze_joined::keys::key_fits]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.key_fits
  (row : rows.Row) («public» : glaze.fips.Public) : Result Bool := do
  let k ← glaze.params.Format.k row.core.format
  let b ←
    glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq «public».format
      row.core.format
  if b
  then
    let i := alloc.vec.Vec.len «public».t1
    if i = k
    then
      let s := alloc.vec.Vec.deref «public».t0
      keys.within s k (-4095)#i64 4096#i64
    else ok false
  else ok false

/-- [glaze_joined::keys::{glaze_joined::keys::List}::row]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.row
  (self : keys.List) (number : Std.U8) : Result (Option rows.Row) := do
  let s := alloc.vec.Vec.deref self.rows
  let b ← core.slice.Slice.contains core.cmp.PartialEqU8 s number
  if b
  then rows.formed number self.form
  else ok none

/-- [glaze_joined::keys::{impl core::ops::drop::Drop for glaze_joined::keys::KeyParts}::drop]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.KeyParts.Insts.CoreOpsDropDrop.drop
  (self : keys.KeyParts) : Result keys.KeyParts := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.share
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  ok { self with share := v, pairs := v1 }

/-- [glaze_joined::keys::{impl core::ops::deref::Deref<glaze_joined::keys::GroupParts> for glaze_joined::keys::Group}::deref]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref
  (self : keys.Group) : Result keys.GroupParts := do
  ok self

/-- [glaze_joined::keys::{impl core::ops::deref::Deref<glaze_joined::keys::KeyParts> for glaze_joined::keys::Key}::deref]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref
  (self : keys.Key) : Result keys.KeyParts := do
  ok self

/-- [glaze_joined::keys::{glaze_joined::keys::Key}::kappa]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.Key.kappa_loop.body
  (self : keys.Key) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
    let i ← Array.index_usize kp.tested.kappa t
    let i1 ← lift (IScalar.cast .I32 i)
    let a ← Array.update out t i1
    ok (cont (iter1, a))

/-- [glaze_joined::keys::{glaze_joined::keys::Key}::kappa]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.Key.kappa_loop
  (iter : core.ops.range.Range Std.Usize) (self : keys.Key)
  (out : Array Std.I32 128#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, out1) => keys.Key.kappa_loop.body self iter1 out1)
    (iter, out)

/-- [glaze_joined::keys::{glaze_joined::keys::Key}::kappa]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.Key.kappa (self : keys.Key) : Result (Array Std.I32 128#usize) := do
  let out := Array.repeat 128#usize 0#i32
  keys.Key.kappa_loop { start := 0#usize, «end» := 128#usize } self out

/-- [glaze_joined::keys::{glaze_joined::keys::Key}::empty]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.Key.empty (id : Std.Usize) : Result keys.Key := do
  let kappa := Array.repeat 256#usize 0#i64
  let inverse := Array.repeat 256#usize 0#i128
  let phi := Array.repeat 256#usize 0#i128
  let variances := Array.repeat 2#usize (0#i64, 1#i64)
  let a := Array.repeat 64#usize 0#u8
  ok
    {
      id,
      share := (alloc.vec.Vec.new (Array Std.I64 256#usize)),
      scale := 1#i64,
      tested :=
        {
          rest :=
            {
              x := (alloc.vec.Vec.new (Array Std.I64 256#usize)),
              scale := 1#i64
            },
          kappa,
          inverse,
          phi,
          variances,
          wide := (0#i64, 1#i64),
          row := 0#u8,
          bound := (0#i64, 1#i64),
          l := 0#usize
        },
      row := 0#u8,
      form := form.Form.PLAIN,
      pairs := (alloc.vec.Vec.new (Array Std.U8 32#usize)),
      set := (alloc.vec.Vec.new Std.Usize),
      group := a
    }

/-- [glaze_joined::keys::{glaze_joined::keys::Key}::hedge]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.Key.hedge
  (self : keys.Key) (step : Std.U8) (request : Slice Std.U8)
  (fresh : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
  let i ← lift (UScalar.cast .U16 kp.id)
  let party ← lift (core.num.U16.to_le_bytes i)
  let out := Array.repeat 64#usize 0#u8
  let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
  let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) kp1.pairs kp2.id
  let s ← lift (Array.to_slice a)
  let kp3 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
  let s1 ← lift (Array.to_slice kp3.group)
  let s2 ← lift (Array.to_slice party)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s4 ←
    lift (Array.to_slice
      (Array.make 6#usize [ s, s1, s2, s3, request, fresh ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/hedge") s4
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s6) ← glaze.draw.Draw.fill d s5
  ok (to_slice_mut_back s6)

/-- [glaze_joined::keys::{glaze_joined::keys::Key}::serves]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.Key.serves (self : keys.Key) (group : keys.Group) : Result Bool := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
  let tested : Bool ←
    if kp.row = gp.row.core.number
    then
      do
      let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
        core.cmp.PartialEqI64 kp1.tested.bound (gp1.follows.numbers.m0,
        gp1.follows.numbers.b)
    else ok false
  let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
  let i := alloc.vec.Vec.len kp1.set
  let sized : Bool ←
    if i = gp.row.core.signers
    then
      do
      let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
      let i1 := alloc.vec.Vec.len kp2.pairs
      ok (i1 = gp.row.core.n)
    else ok false
  let sized1 : Bool ←
    if sized
    then
      do
      let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
      let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
      let i1 ← rows.scale gp2.row
      ok (kp2.scale = i1)
    else ok false
  let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
  let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 kp2.group
      gp2.digest
  if b
  then
    let kp3 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self
    let gp3 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
    let b1 ← form.Form.Insts.CoreCmpPartialEqForm.eq kp3.form gp3.row.form
    if b1
    then if tested
         then ok sized1
         else ok false
    else ok false
  else ok false

/-- [glaze_joined::keys::blank]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.blank_loop.body
  (fresh : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (any : Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← Slice.index_usize fresh i
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, any1))

/-- [glaze_joined::keys::blank]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.blank_loop
  (iter : core.ops.range.Range Std.Usize) (fresh : Slice Std.U8) (any : Std.U8)
  :
  Result Std.U8
  := do
  loop
    (fun (iter1, any1) => keys.blank_loop.body fresh iter1 any1)
    (iter, any)

/-- [glaze_joined::keys::blank]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.blank (fresh : Slice Std.U8) : Result Bool := do
  let i := Slice.len fresh
  let any ← keys.blank_loop { start := 0#usize, «end» := i } fresh 0#u8
  let i1 ← core.hint.black_box any
  ct.open core.core.marker.CopyBool (i1 = 0#u8)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::formed]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.List.formed_loop0_loop0.body
  (sets : Slice Std.U32) («class» : glaze.params.Row) (sizes : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let b : Bool ←
      if i = 0#usize
      then ok true
      else
        do
        let i1 ← i - 1#usize
        let i2 ← Slice.index_usize sets i1
        let i3 ← Slice.index_usize sets i
        ok (i2 < i3)
    let i1 ← Slice.index_usize sets i
    let i2 ← «class».n % 32#usize
    let i3 ← i1 >>> i2
    let b1 : Bool ←
      if i3 = 0#u32
      then
        do
        let i4 ← Slice.index_usize sets i
        let i5 ← core.num.U32.count_ones i4
        let i6 ← sizes >>> i5
        let i7 ← lift (i6 &&& 1#u64)
        ok (i7 = 1#u64)
      else ok false
    ok (cont (iter1, (ok1 && b) && b1))

/-- [glaze_joined::keys::{glaze_joined::keys::List}::formed]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.List.formed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sets : Slice Std.U32)
  («class» : glaze.params.Row) (ok1 : Bool) (sizes : Std.U64) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keys.List.formed_loop0_loop0.body sets «class» sizes
      iter1 ok2)
    (iter, ok1)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::formed]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.List.formed_loop0.body
  (form1 : form.Form) (rows1 : Slice Std.U8) (sets : Slice Std.U32)
  («class» : glaze.params.Row) (h : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (sizes : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.U64)
    (Option keys.List))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := Slice.len sets
    let ok2 ←
      keys.List.formed_loop0_loop0 { start := 0#usize, «end» := i } sets
        «class» ok1 sizes
    if ok2
    then
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 rows1
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 sets
      ok (done (some { form := form1, rows := v, sets := v1 }))
    else ok (done none)
  | some i =>
    let i1 ← Slice.index_usize rows1 i
    let o1 ← rows.formed i1 form1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b : Bool ←
        if i = 0#usize
        then ok true
        else
          do
          let i2 ← i - 1#usize
          let i3 ← Slice.index_usize rows1 i2
          let i4 ← Slice.index_usize rows1 i
          ok (i3 < i4)
      let b1 ←
        glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq val.core.format
          «class».format
      let b2 : Bool ←
        if b1
        then
          do
          let b3 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64
              val.core.widths «class».widths
          if b3
          then
            if val.core.t = «class».t
            then ok (val.core.n = «class».n)
            else ok false
          else ok false
        else ok false
      let i2 ← Slice.index_usize rows1 i
      let o2 ← rows.row i2
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i3 ← Array.index_usize val1.groups 0#usize
        let i4 ← 1#u64 <<< val.core.signers
        let sizes1 ← lift (sizes ||| i4)
        ok (cont (iter1, ((ok1 && b) && b2) && (i3 = h), sizes1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o3 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            keys.List residual
        ok (done o3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          keys.List residual
      ok (done o2)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::formed]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.List.formed_loop0
  (iter : core.ops.range.Range Std.Usize) (form1 : form.Form)
  (rows1 : Slice Std.U8) (sets : Slice Std.U32) («class» : glaze.params.Row)
  (h : Std.I64) (ok1 : Bool) (sizes : Std.U64) :
  Result (Option keys.List)
  := do
  loop
    (fun (iter1, ok2, sizes1) => keys.List.formed_loop0.body form1 rows1 sets
      «class» h iter1 ok2 sizes1)
    (iter, ok1, sizes)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::formed]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.formed
  (form1 : form.Form) (rows1 : Slice Std.U8) (sets : Slice Std.U32) :
  Result (Option keys.List)
  := do
  let b ← core.slice.Slice.is_empty rows1
  if b
  then ok none
  else
    let i ← Slice.index_usize rows1 0#usize
    let o ← rows.formed i form1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← Slice.index_usize rows1 0#usize
      let o1 ← rows.row i1
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let h ← Array.index_usize val1.groups 0#usize
        let i2 := Slice.len rows1
        let («class», ok1) ←
          if i2 < 256#usize
          then ok (val.core, decide (val.core.n < 32#usize))
          else ok (val.core, false)
        let i3 := Slice.len rows1
        keys.List.formed_loop0 { start := 0#usize, «end» := i3 } form1 rows1
          sets «class» h ok1 0#u64
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          keys.List residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        keys.List residual

/-- [glaze_joined::keys::{glaze_joined::keys::List}::new]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.new
  (rows1 : Slice Std.U8) (sets : Slice Std.U32) :
  Result (Option keys.List)
  := do
  keys.List.formed form.Form.PLAIN rows1 sets

/-- [glaze_joined::keys::{glaze_joined::keys::List}::form]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.impl.form (self : keys.List) : Result form.Form := do
  ok self.form

/-- [glaze_joined::keys::{glaze_joined::keys::List}::rows]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.impl.rows (self : keys.List) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.rows)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::sets]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.impl.sets (self : keys.List) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.sets)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::serves]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.serves
  (self : keys.List) (row : rows.Row) (set : Slice Std.Usize) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global self.sets
  let listed : Bool ←
    if b
    then ok true
    else
      do
      let s := alloc.vec.Vec.deref self.sets
      let i ← glaze.list.mask set
      core.slice.Slice.contains core.cmp.PartialEqU32 s i
  let s := alloc.vec.Vec.deref self.rows
  let b1 ← core.slice.Slice.contains core.cmp.PartialEqU8 s row.core.number
  let named : Bool ←
    if b1
    then form.Form.Insts.CoreCmpPartialEqForm.eq row.form self.form
    else ok false
  if named
  then
    let i := Slice.len set
    if i = row.core.signers
    then ok listed
    else ok false
  else ok false

/-- [glaze_joined::keys::{glaze_joined::keys::List}::expand]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.List.expand_loop0.body
  (f : form.Form) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (records : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done records)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let o1 ← keys.List.row { form := f, rows := v, sets := v1 } i1
    match o1 with
    | none => ok (cont (iter1, records))
    | some row =>
      let v2 ← rows.record row
      let s := alloc.vec.Vec.deref v2
      let records1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 records s
      ok (cont (iter1, records1))

/-- [glaze_joined::keys::{glaze_joined::keys::List}::expand]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.List.expand_loop0
  (iter : core.ops.range.Range Std.Usize) (f : form.Form)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U32)
  (records : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, records1) => keys.List.expand_loop0.body f v v1 iter1
      records1)
    (iter, records)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::expand]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.List.expand_loop1.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let sets1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sets s
    ok (cont (iter1, sets1))

/-- [glaze_joined::keys::{glaze_joined::keys::List}::expand]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.List.expand_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (sets : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sets1) => keys.List.expand_loop1.body v iter1 sets1)
    (iter, sets)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::expand]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.expand
  (self : keys.List) (fresh : Array Std.U8 32#usize)
  (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i := alloc.vec.Vec.len self.rows
  let records ←
    keys.List.expand_loop0 { start := 0#usize, «end» := i } self.form 
      self.rows self.sets (alloc.vec.Vec.new Std.U8)
  let i1 := alloc.vec.Vec.len self.sets
  let sets ←
    keys.List.expand_loop1 { start := 0#usize, «end» := i1 } self.sets
      (alloc.vec.Vec.new Std.U8)
  let s ← lift (Array.to_slice fresh)
  let s1 := alloc.vec.Vec.deref records
  let s2 := alloc.vec.Vec.deref sets
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/deal-list") s3
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← glaze.draw.Draw.fill d s4
  ok (to_slice_mut_back s5)

/-- [glaze_joined::keys::{glaze_joined::keys::List}::seed]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.List.seed
  (self : keys.List) (fresh : Array Std.U8 32#usize)
  (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  keys.List.expand self fresh out

/-- [glaze_joined::keys::VERSION]
    Source: 'glaze/joined/src/keys.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.keys.VERSION : Std.U8 := 1#u8

/-- [glaze_joined::keys::{impl core::ops::drop::Drop for glaze_joined::keys::Entry}::drop]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.Entry.Insts.CoreOpsDropDrop.drop
  (self : keys.Entry) : Result keys.Entry := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.share
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.rest
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.kappa
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.digest
  ok
    { self with share := v, rest := v1, kappa := a, pairs := v2, digest := a1 }

/-- [glaze_joined::keys::values]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.values_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let a ← Slice.index_usize x j
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let a1 ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a1)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_joined::keys::values]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (j : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keys.values_loop0_loop0.body x j iter1 out1)
    (iter, out)

/-- [glaze_joined::keys::values]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.values_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      keys.values_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N } x out
        j
    ok (cont (iter1, out1))

/-- [glaze_joined::keys::values]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.values_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keys.values_loop0.body x iter1 out1)
    (iter, out)

/-- [glaze_joined::keys::values]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.values
  (x : Slice (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← 8#usize * glaze.ring.N
  let i1 := Slice.len x
  let i2 ← i * i1
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 := Slice.len x
  keys.values_loop0 { start := 0#usize, «end» := i3 } x out

/-- [glaze_joined::keys::digest]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.digest_loop0.body
  (a : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (kappa : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some t =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) kappa
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.hcast .U32 i)
    let a1 ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a1)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let kappa1 := deref_mut_back v1
    ok (cont (iter1, kappa1))

/-- [glaze_joined::keys::digest]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.digest_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (kappa : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, kappa1) => keys.digest_loop0.body a iter1 kappa1)
    (iter, kappa)

/-- [glaze_joined::keys::digest]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.digest_loop1.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pairs
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 i1
    let s ← lift (Array.to_slice a)
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
    let pairs1 := deref_mut_back v3
    ok (cont (iter1, pairs1))

/-- [glaze_joined::keys::digest]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.digest_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (pairs : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, pairs1) => keys.digest_loop1.body v v1 iter1 pairs1)
    (iter, pairs)

/-- [glaze_joined::keys::digest]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.digest
  (g : Array Std.U8 64#usize) (row : rows.Row) (e : keys.Entry) :
  Result (Array Std.U8 64#usize)
  := do
  let s := alloc.vec.Vec.deref e.share
  let share ← keys.values s
  let s1 := alloc.vec.Vec.deref e.rest
  let rest ← keys.values s1
  let i ← 4#usize * glaze.ring.N
  let i1 ← i / 2#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let kappa ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← glaze.ring.N / 2#usize
  let kappa1 ←
    keys.digest_loop0 { start := 0#usize, «end» := i2 } e.kappa kappa
  let i3 := alloc.vec.Vec.len e.set
  let i4 ← 32#usize * i3
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i4
  let pairs ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i5 := alloc.vec.Vec.len e.set
  let pairs1 ←
    keys.digest_loop1 { start := 0#usize, «end» := i5 } e.set e.pairs pairs
  let s2 := alloc.vec.Vec.deref e.set
  let i6 ← glaze.list.mask s2
  let set ← lift (core.num.U32.to_le_bytes i6)
  let i7 ← lift (IScalar.hcast .U32 e.scale)
  let scale ← lift (core.num.U32.to_le_bytes i7)
  let i8 ← lift (UScalar.cast .U8 e.id)
  let record ← rows.record row
  let out := Array.repeat 64#usize 0#u8
  let s3 ← lift (Array.to_slice g)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ keys.VERSION ]))
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ i8 ]))
  let s6 := alloc.vec.Vec.deref record
  let s7 ← lift (Array.to_slice set)
  let s8 ← lift (Array.to_slice scale)
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) share
  let s9 := alloc.vec.Vec.deref v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) rest
  let s10 := alloc.vec.Vec.deref v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) kappa1
  let s11 := alloc.vec.Vec.deref v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pairs1
  let s12 := alloc.vec.Vec.deref v5
  let s13 ←
    lift (Array.to_slice
      (Array.make 10#usize [ s3, s4, s5, s6, s7, s8, s9, s10, s11, s12 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/entry") s13
  let (s14, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s15) ← glaze.draw.Draw.fill d s14
  ok (to_slice_mut_back s15)

/-- [glaze_joined::keys::keys_apart]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.keys_apart_loop0_loop0.body
  (pairs : Slice (Array Std.U8 32#usize)) (id : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some b =>
    let a ← Slice.index_usize pairs j
    let i ← Array.index_usize a b
    let a1 ← Slice.index_usize pairs id
    let i1 ← Array.index_usize a1 b
    let i2 ← lift (i ^^^ i1)
    let differ1 ← lift (differ ||| i2)
    ok (cont (iter1, differ1))

/-- [glaze_joined::keys::keys_apart]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.keys_apart_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (id : Std.Usize) (j : Std.Usize)
  (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => keys.keys_apart_loop0_loop0.body pairs id j iter1
      differ1)
    (iter, differ)

/-- [glaze_joined::keys::keys_apart]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.keys_apart_loop0.body
  (pairs : Slice (Array Std.U8 32#usize)) (id : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (equal : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done equal)
  | some j =>
    let differ ← lift (UScalar.cast_fromBool .U8 (j = id))
    let differ1 ←
      keys.keys_apart_loop0_loop0 { start := 0#usize, «end» := 32#usize } pairs
        id j differ
    let i ← lift (UScalar.cast_fromBool .U8 (differ1 = 0#u8))
    let equal1 ← lift (equal ||| i)
    ok (cont (iter1, equal1))

/-- [glaze_joined::keys::keys_apart]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.keys_apart_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (id : Std.Usize) (equal : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, equal1) => keys.keys_apart_loop0.body pairs id iter1 equal1)
    (iter, equal)

/-- [glaze_joined::keys::keys_apart]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.keys_apart
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (id : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len pairs
  let equal ←
    keys.keys_apart_loop0 { start := 0#usize, «end» := i } pairs id 0#u8
  let b ← ct.open core.core.marker.CopyBool (equal = 0#u8)
  if b
  then glaze.session.pairs_apart pairs set core.num.Usize.MAX
  else ok false

/-- [glaze_joined::keys::sized]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.sized_loop.body
  (i : Std.Usize) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i1 =>
    let i2 ← Slice.index_usize set i1
    let (iter2, b) ←
      if i2 < i
      then
        do
        let b1 : Bool ←
          if i1 = 0#usize
          then ok true
          else
            do
            let i3 ← i1 - 1#usize
            let i4 ← Slice.index_usize set i3
            let i5 ← Slice.index_usize set i1
            ok (i4 < i5)
        ok (iter1, b1)
      else ok (iter1, false)
    ok (cont (iter2, fits && b))

/-- [glaze_joined::keys::sized]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.sized_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (set : Slice Std.Usize) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => keys.sized_loop.body i set iter1 fits1)
    (iter, fits)

/-- [glaze_joined::keys::sized]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.sized
  (row : rows.Row) (set : Slice Std.Usize) (id : Std.Usize)
  (lengths : Array Std.Usize 3#usize) (d : Std.I64) :
  Result Bool
  := do
  let i ← glaze.params.Format.l row.core.format
  let i1 ← glaze.params.Format.k row.core.format
  let polys ← i + i1
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize set id
  let fits : Bool ←
    if b
    then
      do
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize lengths
          (Array.make 3#usize [ polys, polys, row.core.n ])
      if b1
      then let i2 ← rows.scale row
           ok (d = i2)
      else ok false
    else ok false
  let i2 := Slice.len set
  keys.sized_loop { start := 0#usize, «end» := i2 } row.core.n set fits

/-- [glaze_joined::keys::centre_fits]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.centre_fits
  (row : rows.Row) (centre : Option (Slice (Array Std.I64 256#usize))) :
  Result Bool
  := do
  let i ← glaze.params.Format.l row.core.format
  let i1 ← glaze.params.Format.k row.core.format
  let polys ← i + i1
  let i2 ← 1#i64 <<< 36#i32
  let most ← i2 - 1#i64
  match centre with
  | none =>
    let i3 ← grid.bits row
    if i3 > 0#u32
    then ok false
    else
      let b ← glaze.params.Row.recentred row.core
      if b
      then let i4 ← Array.index_usize row.groups 0#usize
           ok (i4 > 0#i64)
      else ok true
  | some u =>
    let i3 ← grid.bits row
    if i3 > 0#u32
    then
      let i4 ← glaze.params.Format.l row.core.format
      let b ← grid.fine u i4
      if b
      then
        let i5 ← grid.bits row
        if i5 > 0#u32
        then
          let b1 ← glaze.params.Row.recentred row.core
          if b1
          then
            let b2 ← glaze.params.Row.recentred row.core
            if b2
            then
              let i6 ← Array.index_usize row.groups 0#usize
              if i6 = 0#i64
              then let i7 ← -. most
                   keys.within u polys i7 most
              else ok false
            else ok false
          else
            let i6 ← 1#i64 <<< grid.BITS
            let i7 ← i6 - 1#i64
            keys.within u polys 0#i64 i7
        else
          let b1 ← glaze.params.Row.recentred row.core
          if b1
          then
            let i6 ← Array.index_usize row.groups 0#usize
            if i6 = 0#i64
            then let i7 ← -. most
                 keys.within u polys i7 most
            else ok false
          else ok false
      else ok false
    else
      let i4 ← grid.bits row
      if i4 > 0#u32
      then
        let b ← glaze.params.Row.recentred row.core
        if b
        then
          let b1 ← glaze.params.Row.recentred row.core
          if b1
          then
            let i5 ← Array.index_usize row.groups 0#usize
            if i5 = 0#i64
            then let i6 ← -. most
                 keys.within u polys i6 most
            else ok false
          else ok false
        else
          let i5 ← 1#i64 <<< grid.BITS
          let i6 ← i5 - 1#i64
          keys.within u polys 0#i64 i6
      else
        let b ← glaze.params.Row.recentred row.core
        if b
        then
          let i5 ← Array.index_usize row.groups 0#usize
          if i5 = 0#i64
          then let i6 ← -. most
               keys.within u polys i6 most
          else ok false
        else ok false

/-- [glaze_joined::keys::given_fits]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.given_fits
  (row : rows.Row) (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  :
  Result Bool
  := do
  match centre with
  | none => keys.centre_fits row none
  | some u => let s := alloc.vec.Vec.deref u
              keys.centre_fits row (some s)

/-- [glaze_joined::keys::inverse_odd]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.inverse_odd_loop.body
  (d : Std.I64) (iter : core.ops.range.Range Std.I32) (x : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done x)
  | some _ =>
    let i ← lift (core.num.I64.wrapping_mul d x)
    let i1 ← lift (core.num.I64.wrapping_sub 2#i64 i)
    let x1 ← lift (core.num.I64.wrapping_mul x i1)
    ok (cont (iter1, x1))

/-- [glaze_joined::keys::inverse_odd]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.inverse_odd_loop
  (iter : core.ops.range.Range Std.I32) (d : Std.I64) (x : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, x1) => keys.inverse_odd_loop.body d iter1 x1)
    (iter, x)

/-- [glaze_joined::keys::inverse_odd]:
    Source: 'glaze/joined/src/keys.rs' -/
@[reducible]
def _root_.glaze_joined.keys.inverse_odd (d : Std.I64) : Result Std.I64 := do
  keys.inverse_odd_loop { start := 0#i32, «end» := 5#i32 } d d

/-- [glaze_joined::keys::summed]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.summed_loop.body
  (members : Slice glaze.dealer.Member) (j : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let m1 ← Slice.index_usize members m
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) m1.share j
    let i1 ← Array.index_usize a i
    let sum1 ← lift (core.num.I64.wrapping_add sum i1)
    ok (cont (iter1, sum1))

/-- [glaze_joined::keys::summed]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.summed_loop
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (j : Std.Usize) (i : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => keys.summed_loop.body members j i iter1 sum1)
    (iter, sum)

/-- [glaze_joined::keys::summed]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.summed
  (members : Slice glaze.dealer.Member) (j : Std.Usize) (i : Std.Usize) :
  Result Std.I64
  := do
  let i1 := Slice.len members
  keys.summed_loop { start := 0#usize, «end» := i1 } members j i 0#i64

/-- [glaze_joined::keys::entry_of]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.entry_of
  (centre : Slice (Array Std.I64 256#usize)) (j : Std.Usize) (i : Std.Usize) :
  Result Std.I64
  := do
  let b ← core.slice.Slice.is_empty centre
  if b
  then ok 0#i64
  else let a ← Slice.index_usize centre j
       Array.index_usize a i

/-- [glaze_joined::keys::sums_to]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.sums_to_loop0_loop0.body
  («public» : glaze.fips.Public) (centre : Slice (Array Std.I64 256#usize))
  (members : Slice glaze.dealer.Member) (bits : Std.U32) (scale : Std.I64)
  (twos : Std.U32) (inverse : Std.I64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U64)
  (squares1 : Array Std.I64 2#usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × (Array
    Std.I64 2#usize) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize)))) (glaze.fips.Public × Std.U64 × (Array Std.I64 2#usize) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («public», off, squares1, sum))
  | some i =>
    let i1 ← keys.summed members j i
    let i2 ← scale >>> bits
    let i3 ← keys.entry_of centre j i
    let i4 ← lift (core.num.I64.wrapping_mul i2 i3)
    let i5 ← lift (core.num.I64.wrapping_sub i1 i4)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v j
    let a1 ← Array.update a i i5
    let v1 := index_mut_back a1
    let sum1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v2 j
    let i6 ← Array.index_usize a2 i
    let i7 ← 1#i64 <<< twos
    let i8 ← i7 - 1#i64
    let i9 ← lift (i6 &&& i8)
    let i10 ← lift (IScalar.hcast .U64 i9)
    let off1 ← lift (off ||| i10)
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum1
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v3 j
    let i11 ← Array.index_usize a3 i
    let i12 ← i11 >>> twos
    let i13 ← lift (core.num.I64.wrapping_mul i12 inverse)
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum1
    let (a4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v4 j
    let a5 ← Array.update a4 i i13
    let v5 := index_mut_back1 a5
    let sum2 := deref_mut_back1 v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum2
    let a6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v6 j
    let i14 ← Array.index_usize a6 i
    let i15 ← 1#i64 <<< 13#i32
    let i16 ← lift (core.num.I64.wrapping_add i14 i15)
    let i17 ← lift (IScalar.hcast .U64 i16)
    let i18 ← i17 >>> 14#i32
    let off2 ← lift (off1 ||| i18)
    let i19 ← glaze.params.Format.l «public».format
    let part ← lift (UScalar.cast_fromBool .Usize (j >= i19))
    let i20 ← Array.index_usize squares1 part
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum2
    let a7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v7 j
    let i21 ← Array.index_usize a7 i
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum2
    let a8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v8 j
    let i22 ← Array.index_usize a8 i
    let i23 ← lift (core.num.I64.wrapping_mul i21 i22)
    let i24 ← lift (core.num.I64.wrapping_add i20 i23)
    let a9 ← Array.update squares1 part i24
    ok (cont (iter1, off2, a9, sum2))

/-- [glaze_joined::keys::sums_to]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.sums_to_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («public» : glaze.fips.Public)
  (centre : Slice (Array Std.I64 256#usize))
  (members : Slice glaze.dealer.Member) (bits : Std.U32) (scale : Std.I64)
  (off : Std.U64) (squares1 : Array Std.I64 2#usize) (twos : Std.U32)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (inverse : Std.I64) (j : Std.Usize) :
  Result (glaze.fips.Public × Std.U64 × (Array Std.I64 2#usize) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, off1, squares2, sum1) => keys.sums_to_loop0_loop0.body
      «public» centre members bits scale twos inverse j iter1 off1 squares2
      sum1)
    (iter, off, squares1, sum)

/-- [glaze_joined::keys::sums_to]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.sums_to_loop0.body
  (centre : Slice (Array Std.I64 256#usize))
  (members : Slice glaze.dealer.Member) (bits : Std.U32) (scale : Std.I64)
  (twos : Std.U32) (inverse : Std.I64) (iter : core.ops.range.Range Std.Usize)
  («public» : glaze.fips.Public) (off : Std.U64)
  (squares1 : Array Std.I64 2#usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.fips.Public ×
    Std.U64 × (Array Std.I64 2#usize) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I64 256#usize)))) (glaze.fips.Public × Std.U64 × (Array Std.I64
    2#usize) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («public», off, squares1, sum))
  | some j =>
    let (public1, off1, squares2, sum1) ←
      keys.sums_to_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N }
        «public» centre members bits scale off squares1 twos sum inverse j
    ok (cont (iter1, public1, off1, squares2, sum1))

/-- [glaze_joined::keys::sums_to]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.sums_to_loop0
  (iter : core.ops.range.Range Std.Usize) («public» : glaze.fips.Public)
  (centre : Slice (Array Std.I64 256#usize))
  (members : Slice glaze.dealer.Member) (bits : Std.U32) (scale : Std.I64)
  (off : Std.U64) (squares1 : Array Std.I64 2#usize) (twos : Std.U32)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (inverse : Std.I64) :
  Result (glaze.fips.Public × Std.U64 × (Array Std.I64 2#usize) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, public1, off1, squares2, sum1) => keys.sums_to_loop0.body
      centre members bits scale twos inverse iter1 public1 off1 squares2 sum1)
    (iter, «public», off, squares1, sum)

/-- [glaze_joined::keys::sums_to]: loop body 3:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.sums_to_loop1_loop0.body
  («public» : glaze.fips.Public)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64)
    (glaze.fips.Public × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («public», off))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) «public».t1 r
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← i2 <<< 13#i32
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) «public».t0 r
    let i4 ← Array.index_usize a1 i
    let t ← i3 + i4
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        image
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v r
    let i5 ← Array.index_usize a2 i
    let i6 ← mldsa.ring.reduce_signed t
    let i7 ← lift (i5 ^^^ i6)
    let i8 ← lift (UScalar.cast .U64 i7)
    let off1 ← lift (off ||| i8)
    ok (cont (iter1, off1))

/-- [glaze_joined::keys::sums_to]: loop 3:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.sums_to_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) («public» : glaze.fips.Public)
  (off : Std.U64)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (r : Std.Usize) :
  Result (glaze.fips.Public × Std.U64)
  := do
  loop
    (fun (iter1, off1) => keys.sums_to_loop1_loop0.body «public» image r iter1
      off1)
    (iter, off)

/-- [glaze_joined::keys::sums_to]: loop body 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.sums_to_loop1.body
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize) («public» : glaze.fips.Public)
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.fips.Public ×
    Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some r =>
    let (public1, off1) ←
      keys.sums_to_loop1_loop0 { start := 0#usize, «end» := glaze.ring.N }
        «public» off image r
    ok (cont (iter1, public1, off1))

/-- [glaze_joined::keys::sums_to]: loop 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.sums_to_loop1
  (iter : core.ops.range.Range Std.Usize) («public» : glaze.fips.Public)
  (off : Std.U64)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result Std.U64
  := do
  loop
    (fun (iter1, public1, off1) => keys.sums_to_loop1.body image iter1 public1
      off1)
    (iter, «public», off)

/-- [glaze_joined::keys::sums_to]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.sums_to
  («public» : glaze.fips.Public) (centre : Slice (Array Std.I64 256#usize))
  (members : Slice glaze.dealer.Member) (bits : Std.U32)
  (floor : Array Std.I64 2#usize) :
  Result Bool
  := do
  let m ← Slice.index_usize members 0#usize
  let squares1 := Array.repeat 2#usize 0#i64
  let i ← lift (IScalar.hcast .U64 m.scale)
  let twos ← core.num.U64.trailing_zeros i
  let a := Array.repeat 256#usize 0#i64
  let m1 ← Slice.index_usize members 0#usize
  let i1 := alloc.vec.Vec.len m1.share
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i1
  let sum ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let i2 ← m.scale >>> twos
  let inverse ← keys.inverse_odd i2
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) sum
  let i3 := alloc.vec.Vec.len v1
  let (public1, off, squares2, sum1) ←
    keys.sums_to_loop0 { start := 0#usize, «end» := i3 } «public» centre
      members bits m.scale 0#u64 squares1 twos sum inverse
  let i4 ← Array.index_usize squares2 0#usize
  let i5 ← Array.index_usize floor 0#usize
  let i6 ← lift (UScalar.cast_fromBool .U64 (i4 < i5))
  let i7 ← Array.index_usize squares2 1#usize
  let i8 ← Array.index_usize floor 1#usize
  let i9 ← lift (UScalar.cast_fromBool .U64 (i7 < i8))
  let i10 ← lift (i6 ||| i9)
  let off1 ← lift (off ||| i10)
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) squares2
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) sum1
  let s := alloc.vec.Vec.deref v2
  let v3 ← glaze.fips.Public.image public1 s
  let image ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) image
  let i11 := alloc.vec.Vec.len v4
  let off2 ←
    keys.sums_to_loop1 { start := 0#usize, «end» := i11 } public1 off1 image
  ct.open core.core.marker.CopyBool (off2 = 0#u64)

/-- [glaze_joined::keys::adds_up]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.adds_up
  («public» : glaze.fips.Public)
  (centre : Option (Slice (Array Std.I64 256#usize)))
  (members : Slice glaze.dealer.Member) (bits : Std.U32)
  (floor : Array Std.I64 2#usize) :
  Result Bool
  := do
  match centre with
  | none =>
    let s ← lift (Array.to_slice (Std.Array.empty (Array Std.I64 256#usize)))
    keys.sums_to «public» s members bits floor
  | some u => keys.sums_to «public» u members bits floor

/-- [glaze_joined::keys::add_outside]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.add_outside_loop0_loop0.body
  (members : Slice glaze.dealer.Member) (set : Slice Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, places))
  | some j =>
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize set j
    if b
    then ok (cont (iter1, all, places))
    else
      let i1 := alloc.vec.Vec.len all
      let places1 ← alloc.vec.Vec.push places i1
      let m ← Slice.index_usize members i
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) m.pairs j
      let all1 ← alloc.vec.Vec.push all a
      ok (cont (iter1, all1, places1))

/-- [glaze_joined::keys::add_outside]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.add_outside_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (set : Slice Std.Usize) (all : alloc.vec.Vec (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, all1, places1) => keys.add_outside_loop0_loop0.body members
      set i iter1 all1 places1)
    (iter, all, places)

/-- [glaze_joined::keys::add_outside]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.add_outside_loop0.body
  (members : Slice glaze.dealer.Member) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, places))
  | some i =>
    let m ← Slice.index_usize members i
    let i1 := alloc.vec.Vec.len m.pairs
    let (all1, places1) ←
      keys.add_outside_loop0_loop0 { start := 0#usize, «end» := i1 } members
        set all places i
    ok (cont (iter1, all1, places1))

/-- [glaze_joined::keys::add_outside]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.add_outside_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (set : Slice Std.Usize) (all : alloc.vec.Vec (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, all1, places1) => keys.add_outside_loop0.body members set
      iter1 all1 places1)
    (iter, all, places)

/-- [glaze_joined::keys::add_outside]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.add_outside
  (members : Slice glaze.dealer.Member) (set : Slice Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len members
  keys.add_outside_loop0 { start := 0#usize, «end» := i } members set all
    places

/-- [glaze_joined::keys::pairs_agree]: loop body 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pairs_agree_loop0_loop0_loop0.body
  (members : Slice glaze.dealer.Member) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some b =>
    let m ← Slice.index_usize members i
    let m1 ← Slice.index_usize members j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) m.pairs m1.id
    let i1 ← Array.index_usize a b
    let m2 ← Slice.index_usize members j
    let m3 ← Slice.index_usize members i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) m2.pairs m3.id
    let i2 ← Array.index_usize a1 b
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [glaze_joined::keys::pairs_agree]: loop 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pairs_agree_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (differ : Std.U8) (i : Std.Usize) (j : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => keys.pairs_agree_loop0_loop0_loop0.body members i
      j iter1 differ1)
    (iter, differ)

/-- [glaze_joined::keys::pairs_agree]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pairs_agree_loop0_loop0.body
  (members : Slice glaze.dealer.Member) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (places : alloc.vec.Vec Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))) × (alloc.vec.Vec Std.Usize) ×
    Std.U8) ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec Std.Usize) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, places, differ))
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        all
    let i1 := alloc.vec.Vec.len v
    let places1 ← alloc.vec.Vec.push places i1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        all
    let m ← Slice.index_usize members i
    let m1 ← Slice.index_usize members j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) m.pairs m1.id
    let v2 ← alloc.vec.Vec.push v1 a
    let all1 := deref_mut_back v2
    let differ1 ←
      keys.pairs_agree_loop0_loop0_loop0
        { start := 0#usize, «end» := 32#usize } members differ i j
    ok (cont (iter1, all1, places1, differ1))

/-- [glaze_joined::keys::pairs_agree]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pairs_agree_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (all : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (places : alloc.vec.Vec Std.Usize) (differ : Std.U8) (i : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec Std.Usize) × Std.U8)
  := do
  loop
    (fun (iter1, all1, places1, differ1) => keys.pairs_agree_loop0_loop0.body
      members i iter1 all1 places1 differ1)
    (iter, all, places, differ)

/-- [glaze_joined::keys::pairs_agree]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pairs_agree_loop0.body
  (members : Slice glaze.dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (places : alloc.vec.Vec Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))) × (alloc.vec.Vec Std.Usize) ×
    Std.U8) ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec Std.Usize) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, places, differ))
  | some i =>
    let i1 := Slice.len members
    let (all1, places1, differ1) ←
      keys.pairs_agree_loop0_loop0 { start := i, «end» := i1 } members all
        places differ i
    ok (cont (iter1, all1, places1, differ1))

/-- [glaze_joined::keys::pairs_agree]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pairs_agree_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (all : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (places : alloc.vec.Vec Std.Usize) (differ : Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec Std.Usize) × Std.U8)
  := do
  loop
    (fun (iter1, all1, places1, differ1) => keys.pairs_agree_loop0.body members
      iter1 all1 places1 differ1)
    (iter, all, places, differ)

/-- [glaze_joined::keys::pairs_agree]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.pairs_agree
  (members : Slice glaze.dealer.Member) (set : Slice Std.Usize) (n : Std.Usize)
  :
  Result Bool
  := do
  let i := Slice.len members
  let count ← i * n
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) count
  let all ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len members
  let (all1, places, differ) ←
    keys.pairs_agree_loop0 { start := 0#usize, «end» := i1 } members all
      (alloc.vec.Vec.new Std.Usize) 0#u8
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) all1
  let (v2, places1) ← keys.add_outside members set v1 places
  let b ← ct.open core.core.marker.CopyBool (differ = 0#u8)
  if b
  then
    let all2 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        all2
    let s := alloc.vec.Vec.deref v3
    let s1 := alloc.vec.Vec.deref places1
    glaze.session.pairs_apart s s1 core.num.Usize.MAX
  else ok false

/-- [glaze_joined::keys::STORED]
    Source: 'glaze/joined/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.keys.STORED : Result Std.I64 := do
  let i ← rows.RESPONSE_PRIME - 1#i64
  i / 2#i64

/-- [glaze_joined::keys::centred]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.centred_loop0_loop0.body
  (share : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize share j
    let i1 ← Array.index_usize a i
    let i2 ← keys.STORED
    let i3 ← i1 + i2
    let i4 ← wire.prime.reduce_signed i3
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← keys.STORED
    let value ← i5 - i6
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) out j
    let a2 ← Array.update a1 i value
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [glaze_joined::keys::centred]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.centred_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize))
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) (j : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => keys.centred_loop0_loop0.body share j iter1 out1)
    (iter, out)

/-- [glaze_joined::keys::centred]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.centred_loop0.body
  (share : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      keys.centred_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N }
        share out j
    ok (cont (iter1, out1))

/-- [glaze_joined::keys::centred]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.centred_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize))
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => keys.centred_loop0.body share iter1 out1)
    (iter, out)

/-- [glaze_joined::keys::centred]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.centred
  (share : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let a := Array.repeat 256#usize 0#i64
  let i := Slice.len share
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let i1 := Slice.len share
  keys.centred_loop0 { start := 0#usize, «end» := i1 } share out

/-- [glaze_joined::keys::bad_share]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.bad_share_loop0_loop0.body
  (row : rows.Row) (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) (most : Std.I64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) (rows.Row ×
    Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, «over»))
  | some i =>
    let a ← Slice.index_usize share j
    let i1 ← Array.index_usize a i
    let i2 ← lift (core.num.I64.wrapping_add i1 most)
    let i3 ← lift (IScalar.hcast .U64 i2)
    let i4 ← lift (IScalar.hcast .U64 most)
    let i5 ← 2#u64 * i4
    let i6 ← lift (IScalar.cast_fromBool .I64 (i3 > i5))
    let over1 ← lift («over» ||| i6)
    if row.core.n = row.core.t
    then
      let a1 ← Slice.index_usize share j
      let i7 ← Array.index_usize a1 i
      let a2 ← Slice.index_usize rest j
      let i8 ← Array.index_usize a2 i
      let i9 ← lift (i7 ^^^ i8)
      let over2 ← lift (over1 ||| i9)
      ok (cont (iter1, over2))
    else ok (cont (iter1, over1))

/-- [glaze_joined::keys::bad_share]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.bad_share_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : rows.Row)
  (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) (most : Std.I64) («over» : Std.I64)
  (j : Std.Usize) :
  Result (rows.Row × Std.I64)
  := do
  loop
    (fun (iter1, over1) => keys.bad_share_loop0_loop0.body row share rest most
      j iter1 over1)
    (iter, «over»)

/-- [glaze_joined::keys::bad_share]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.bad_share_loop0.body
  (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) (most : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (row : rows.Row) («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rows.Row × Std.I64)
    Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some j =>
    let (row1, over1) ←
      keys.bad_share_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N }
        row share rest most «over» j
    ok (cont (iter1, row1, over1))

/-- [glaze_joined::keys::bad_share]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.bad_share_loop0
  (iter : core.ops.range.Range Std.Usize) (row : rows.Row)
  (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) (most : Std.I64) («over» : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, row1, over1) => keys.bad_share_loop0.body share rest most
      iter1 row1 over1)
    (iter, row, «over»)

/-- [glaze_joined::keys::bad_share]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.bad_share
  (row : rows.Row) (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) (most : Std.I64) :
  Result Bool
  := do
  let i := Slice.len share
  let «over» ←
    keys.bad_share_loop0 { start := 0#usize, «end» := i } row share rest most
      0#i64
  ct.open core.core.marker.CopyBool («over» != 0#i64)

/-- [glaze_joined::keys::thin]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.thin_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (squares1 : Array Std.I64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    2#usize)) (Array Std.I64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares1)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let i2 ← Array.index_usize a1 i
    let i3 ← i1 * i2
    let i4 ← lift (UScalar.cast_fromBool .Usize (j >= l))
    let i5 ← Array.index_usize squares1 i4
    let i6 ← i5 + i3
    let a2 ← Array.update squares1 i4 i6
    ok (cont (iter1, a2))

/-- [glaze_joined::keys::thin]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.thin_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (squares1 : Array Std.I64 2#usize) (j : Std.Usize) :
  Result (Array Std.I64 2#usize)
  := do
  loop
    (fun (iter1, squares2) => keys.thin_loop0_loop0.body v l j iter1 squares2)
    (iter, squares1)

/-- [glaze_joined::keys::thin]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.thin_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (squares1 : Array Std.I64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    2#usize)) (Array Std.I64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares1)
  | some j =>
    let squares2 ←
      keys.thin_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N } v l
        squares1 j
    ok (cont (iter1, squares2))

/-- [glaze_joined::keys::thin]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.thin_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (squares1 : Array Std.I64 2#usize) :
  Result (Array Std.I64 2#usize)
  := do
  loop
    (fun (iter1, squares2) => keys.thin_loop0.body v l iter1 squares2)
    (iter, squares1)

/-- [glaze_joined::keys::thin]: loop body 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.thin_loop1.body
  (f : glaze.params.Format) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32) (i9 : Std.Usize)
  (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64) (i13 : Std.I64)
  (i14 : Std.I64) (i15 : Std.I64) (i16 : Std.Usize) (i17 : Std.I64)
  (i18 : Std.U32) (i19 : Std.U32) (a1 : Array Std.I64 2#usize) (f1 : form.Form)
  (i20 : Std.I64) (l : Std.Usize) (squares1 : Array Std.I64 2#usize)
  (iter : core.ops.range.Range Std.Usize) (under : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done under)
  | some p =>
    let i21 ← glaze.params.Format.k f
    let i22 ← Array.index_usize (Array.make 2#usize [ l, i21 ]) p
    let count ← i22 * glaze.ring.N
    let i23 ← Array.index_usize a p
    let width ← i23 * i20
    let i24 ← lift (UScalar.hcast .I128 count)
    let i25 ← width * width
    let i26 ← lift (IScalar.cast .I128 i25)
    let i27 ← i24 * i26
    let i28 ←
      rows.rest_variance
        {
          core :=
            {
              format := f,
              t := i,
              n := i1,
              signers := i2,
              widths := a,
              dev1 := i3,
              dev2 := i4,
              b := i5,
              level := i6,
              chain := i7,
              cell_bits := i8,
              per_block := i9,
              number := i10,
              dev0 := i11,
              bar := i12
            },
          b5 := i13,
          m1 := i14,
          slack := i15,
          comb := i16,
          d0 := i17,
          centrings := i18,
          moves := i19,
          groups := a1,
          form := f1
        }
    let i29 ← lift (IScalar.cast .I128 i28)
    let i30 ← i27 * i29
    let mean ← i30 / 1000000000#i128
    let i31 ← Array.index_usize squares1 p
    let i32 ← mean / 2#i128
    let i33 ← lift (IScalar.cast .I64 i32)
    ok (cont (iter1, under || (i31 < i33)))

/-- [glaze_joined::keys::thin]: loop 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.thin_loop1
  (iter : core.ops.range.Range Std.Usize) (f : glaze.params.Format)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.I64 2#usize)
  (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.Usize)
  (i8 : Std.U32) (i9 : Std.Usize) (i10 : Std.U8) (i11 : Std.I64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.I64)
  (i16 : Std.Usize) (i17 : Std.I64) (i18 : Std.U32) (i19 : Std.U32)
  (a1 : Array Std.I64 2#usize) (f1 : form.Form) (i20 : Std.I64) (l : Std.Usize)
  (squares1 : Array Std.I64 2#usize) (under : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, under1) => keys.thin_loop1.body f i i1 i2 a i3 i4 i5 i6 i7 i8
      i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 a1 f1 i20 l squares1 iter1
      under1)
    (iter, under)

/-- [glaze_joined::keys::thin]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.thin (row : rows.Row) (rest : glaze.key.Rest) : Result Bool := do
  let l ← glaze.params.Format.l row.core.format
  let squares1 := Array.repeat 2#usize 0#i64
  let i := alloc.vec.Vec.len rest.x
  let squares2 ←
    keys.thin_loop0 { start := 0#usize, «end» := i } rest.x l squares1
  let under ←
    keys.thin_loop1 { start := 0#usize, «end» := 2#usize } row.core.format
      row.core.t row.core.n row.core.signers row.core.widths row.core.dev1
      row.core.dev2 row.core.b row.core.level row.core.chain row.core.cell_bits
      row.core.per_block row.core.number row.core.dev0 row.core.bar row.b5
      row.m1 row.slack row.comb row.d0 row.centrings row.moves row.groups
      row.form rest.scale l squares2 false
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) squares2
  ct.open core.core.marker.CopyBool under

/-- [glaze_joined::keys::verdict]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.verdict
  (row : rows.Row) (check : glaze.params.Derived) (rest : glaze.key.Rest) :
  Result (core.result.Result (Array Std.I64 256#usize) glaze.key.KeyCheck)
  := do
  let i ← grid.bits row
  if i > 0#u32
  then grid.check check rest
  else
    let r ← glaze.key.design row.core check rest
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (kappa, gamma) := val
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          I128.Insts.ZeroizeDefaultIsZeroes) gamma
      ok (core.result.Result.Ok kappa)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.I64 256#usize) (core.convert.FromSame glaze.key.KeyCheck)
        residual

/-- [glaze_joined::keys::completed]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.completed_loop.body
  (kappa : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I32 i)
    let a1 ← Array.update a t i1
    ok (cont (iter1, a1))

/-- [glaze_joined::keys::completed]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.completed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (kappa : Array Std.I64 256#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, a1) => keys.completed_loop.body kappa iter1 a1)
    (iter, a)

/-- [glaze_joined::keys::completed]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.completed
  (row : rows.Row) (check : glaze.params.Derived)
  («name» : Array Std.U8 64#usize) (e : keys.Entry) :
  Result ((core.result.Result Unit keys.Dealing) × keys.Entry)
  := do
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI64) e.rest
  let r ← keys.verdict row check { x := v, scale := e.scale }
  match r with
  | core.result.Result.Ok kappa =>
    let i ← glaze.ring.N / 2#usize
    let a ← keys.completed_loop { start := 0#usize, «end» := i } e.kappa kappa
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) kappa
    let b ← keys.thin row { x := v, scale := e.scale }
    if b
    then
      ok (core.result.Result.Err keys.Dealing.Unsupported,
        { e with kappa := a })
    else
      let a1 ← keys.digest «name» row { e with kappa := a }
      ok (core.result.Result.Ok (), { e with kappa := a, digest := a1 })
  | core.result.Result.Err why =>
    ok (core.result.Result.Err (keys.Dealing.Check why), e)

/-- [glaze_joined::keys::entry]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.entry
  (row : rows.Row) (check : glaze.params.Derived)
  («name» : Array Std.U8 64#usize) (set : Slice Std.Usize)
  (m : glaze.dealer.Member) :
  Result (core.result.Result keys.Entry keys.Dealing)
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
  let s := alloc.vec.Vec.deref m.share
  let v1 ← keys.centred s
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI64) m.rest
  let a := Array.repeat 128#usize 0#i32
  let v3 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) m.pairs
  let a1 := Array.repeat 64#usize 0#u8
  let (r, e) ←
    keys.completed row check «name»
      {
        id := m.id,
        row := row.core.number,
        form := row.form,
        set := v,
        share := v1,
        rest := v2,
        scale := m.scale,
        kappa := a,
        pairs := v3,
        digest := a1
      }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keys.Entry (core.convert.FromSame keys.Dealing) residual

/-- [glaze_joined::keys::check_members]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.check_members_loop0.body
  (members : Slice glaze.dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (set : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some i =>
    let m ← Slice.index_usize members i
    let set1 ← alloc.vec.Vec.push set m.id
    ok (cont (iter1, set1))

/-- [glaze_joined::keys::check_members]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.check_members_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (set : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, set1) => keys.check_members_loop0.body members iter1 set1)
    (iter, set)

/-- [glaze_joined::keys::check_members]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.check_members_loop1.body
  (members : Slice glaze.dealer.Member) (r : glaze.params.Row) (i : Std.I64)
  (i1 : Std.I64) (i2 : Std.I64) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.U32)
  (i6 : Std.U32) (a : Array Std.I64 2#usize) (f : form.Form)
  (set : alloc.vec.Vec Std.Usize) (most : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i7 =>
    let m ← Slice.index_usize members i7
    let (m1, fits1) ←
      if fits
      then
        do
        let s := alloc.vec.Vec.deref set
        let i8 := alloc.vec.Vec.len m.share
        let i9 := alloc.vec.Vec.len m.rest
        let i10 := alloc.vec.Vec.len m.pairs
        let fits2 ←
          keys.sized
            {
              core := r,
              b5 := i,
              m1 := i1,
              slack := i2,
              comb := i3,
              d0 := i4,
              centrings := i5,
              moves := i6,
              groups := a,
              form := f
            } s m.id (Array.make 3#usize [ i8, i9, i10 ]) m.scale
        ok (m, fits2)
      else ok (m, false)
    if fits1
    then
      let s := alloc.vec.Vec.deref m1.share
      let s1 := alloc.vec.Vec.deref m1.rest
      let b ←
        keys.bad_share
          {
            core := r,
            b5 := i,
            m1 := i1,
            slack := i2,
            comb := i3,
            d0 := i4,
            centrings := i5,
            moves := i6,
            groups := a,
            form := f
          } s s1 most
      ok (cont (iter1, ¬ b))
    else ok (cont (iter1, false))

/-- [glaze_joined::keys::check_members]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.check_members_loop1
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (r : glaze.params.Row) (i : Std.I64) (i1 : Std.I64) (i2 : Std.I64)
  (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.U32) (i6 : Std.U32)
  (a : Array Std.I64 2#usize) (f : form.Form) (set : alloc.vec.Vec Std.Usize)
  (fits : Bool) (most : Std.I64) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => keys.check_members_loop1.body members r i i1 i2 i3
      i4 i5 i6 a f set most iter1 fits1)
    (iter, fits)

/-- [glaze_joined::keys::check_members]: loop body 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.check_members_loop2.body
  (members : Slice glaze.dealer.Member) (f : glaze.params.Format)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.I64 2#usize)
  (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.Usize)
  (i8 : Std.U32) (i9 : Std.Usize) (i10 : Std.U8) (i11 : Std.I64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.I64)
  (i16 : Std.Usize) (i17 : Std.I64) (i18 : Std.U32) (i19 : Std.U32)
  (a1 : Array Std.I64 2#usize) (f1 : form.Form) (set : alloc.vec.Vec Std.Usize)
  (check : glaze.params.Derived) («name» : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec keys.Entry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keys.Entry)) (core.result.Result (alloc.vec.Vec keys.Entry) keys.Dealing))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i20 =>
    let s := alloc.vec.Vec.deref set
    let m ← Slice.index_usize members i20
    let r ←
      keys.entry
        {
          core :=
            {
              format := f,
              t := i,
              n := i1,
              signers := i2,
              widths := a,
              dev1 := i3,
              dev2 := i4,
              b := i5,
              level := i6,
              chain := i7,
              cell_bits := i8,
              per_block := i9,
              number := i10,
              dev0 := i11,
              bar := i12
            },
          b5 := i13,
          m1 := i14,
          slack := i15,
          comb := i16,
          d0 := i17,
          centrings := i18,
          moves := i19,
          groups := a1,
          form := f1
        } check «name» s m
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec keys.Entry) (core.convert.FromSame keys.Dealing)
          residual
      ok (done r1)

/-- [glaze_joined::keys::check_members]: loop 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.check_members_loop2
  (iter : core.ops.range.Range Std.Usize) (members : Slice glaze.dealer.Member)
  (f : glaze.params.Format) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32) (i9 : Std.Usize)
  (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64) (i13 : Std.I64)
  (i14 : Std.I64) (i15 : Std.I64) (i16 : Std.Usize) (i17 : Std.I64)
  (i18 : Std.U32) (i19 : Std.U32) (a1 : Array Std.I64 2#usize) (f1 : form.Form)
  (set : alloc.vec.Vec Std.Usize) (check : glaze.params.Derived)
  («name» : Array Std.U8 64#usize) (out : alloc.vec.Vec keys.Entry) :
  Result (core.result.Result (alloc.vec.Vec keys.Entry) keys.Dealing)
  := do
  loop
    (fun (iter1, out1) => keys.check_members_loop2.body members f i i1 i2 a i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 a1 f1 set check
      «name» iter1 out1)
    (iter, out)

/-- [glaze_joined::keys::check_members]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.check_members
  (list : keys.List) (number : Std.U8) («public» : glaze.fips.Public)
  (centre : Option (Slice (Array Std.I64 256#usize)))
  (members : Slice glaze.dealer.Member) :
  Result (core.result.Result (alloc.vec.Vec keys.Entry) keys.Dealing)
  := do
  let o ← keys.List.row list number
  let r ← core.option.Option.ok_or o keys.Dealing.Unsupported
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len members
    let set := alloc.vec.Vec.with_capacity Std.Usize i
    let i1 := Slice.len members
    let set1 ←
      keys.check_members_loop0 { start := 0#usize, «end» := i1 } members set
    let s := alloc.vec.Vec.deref set1
    let b ← keys.List.serves list val s
    let (centre1, fits) ←
      if b
      then
        do
        let b1 ← keys.key_fits val «public»
        let b2 ← if b1
                 then keys.centre_fits val centre
                 else ok false
        ok (centre, b2)
      else ok (centre, false)
    let i2 ← Array.index_usize val.groups 0#usize
    let bits ← grid.bits val
    let most ←
      if bits > 0#u32
      then do
           let i3 ← 1#i64 <<< 47#i32
           i3 - 1#i64
      else do
           let i3 ← 1#i64 <<< 40#i32
           i3 - 1#i64
    let i3 := Slice.len members
    let fits1 ←
      keys.check_members_loop1 { start := 0#usize, «end» := i3 } members
        val.core val.b5 val.m1 val.slack val.comb val.d0 val.centrings
        val.moves val.groups val.form set1 (fits && (i2 = 0#i64)) most
    if fits1
    then
      let s1 := alloc.vec.Vec.deref set1
      let b1 ← keys.pairs_agree members s1 val.core.n
      if b1
      then
        let a ← grid.floor val
        let b2 ← keys.adds_up «public» centre1 members bits a
        if b2
        then
          let f ← rows.follows val
          let «name» ← glaze.session.key_name «public»
          let i4 := Slice.len members
          let out := alloc.vec.Vec.with_capacity keys.Entry i4
          let i5 := Slice.len members
          keys.check_members_loop2 { start := 0#usize, «end» := i5 } members
            val.core.format val.core.t val.core.n val.core.signers
            val.core.widths val.core.dev1 val.core.dev2 val.core.b
            val.core.level val.core.chain val.core.cell_bits val.core.per_block
            val.core.number val.core.dev0 val.core.bar val.b5 val.m1 
            val.slack val.comb val.d0 val.centrings val.moves val.groups
            val.form set1 f.check «name» out
        else ok (core.result.Result.Err keys.Dealing.Unsupported)
      else ok (core.result.Result.Err keys.Dealing.Unsupported)
    else ok (core.result.Result.Err keys.Dealing.Unsupported)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec keys.Entry) (core.convert.FromSame keys.Dealing) residual

/-- [glaze_joined::keys::entries]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.entries
  (list : keys.List) (number : Std.U8) («public» : glaze.fips.Public)
  (centre : Option (Slice (Array Std.I64 256#usize)))
  (members : Slice glaze.dealer.Member) :
  Result (core.result.Result (alloc.vec.Vec keys.Entry) keys.Dealing)
  := do
  keys.check_members list number «public» centre members

/-- [glaze_joined::keys::pieces]: loop body 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pieces_loop0_loop0_loop0.body
  (p : alloc.vec.Vec (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) p j
    let i1 ← Array.index_usize a i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v j
    let i2 ← Array.index_usize a1 i
    let i3 ← i2 + i1
    let a2 ← Array.update a1 i i3
    let v1 := index_mut_back a2
    let z := deref_mut_back v1
    ok (cont (iter1, z))

/-- [glaze_joined::keys::pieces]: loop 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pieces_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (p : alloc.vec.Vec (Array Std.I64 256#usize)) (j : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sum1) => keys.pieces_loop0_loop0_loop0.body p j iter1 sum1)
    (iter, sum)

/-- [glaze_joined::keys::pieces]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pieces_loop0_loop0.body
  (p : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let sum1 ←
      keys.pieces_loop0_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N }
        sum p j
    ok (cont (iter1, sum1))

/-- [glaze_joined::keys::pieces]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pieces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (p : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sum1) => keys.pieces_loop0_loop0.body p iter1 sum1)
    (iter, sum)

/-- [glaze_joined::keys::pieces]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pieces_loop0.body
  (l : Std.Usize) (k : Std.Usize) (sampler : glaze.nonce.Samplers)
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize))))
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
    256#usize)))) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize)))) (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I64 256#usize)))) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, shares, sum))
  | some _ =>
    let (p, d1) ← glaze.nonce.Samplers.draw sampler d
    let i ← l + k
    let sum1 ← keys.pieces_loop0_loop0 { start := 0#usize, «end» := i } sum p
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) shares
    let v1 ← alloc.vec.Vec.push v p
    let shares1 := deref_mut_back v1
    ok (cont (iter1, d1, shares1, sum1))

/-- [glaze_joined::keys::pieces]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (k : Std.Usize)
  (d : glaze.draw.Draw) (sampler : glaze.nonce.Samplers)
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize))))
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.I64 256#usize)))) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, d1, shares1, sum1) => keys.pieces_loop0.body l k sampler iter1
      d1 shares1 sum1)
    (iter, d, shares, sum)

/-- [glaze_joined::keys::pieces]: loop body 4:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pieces_loop1_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))))) (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 32#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, pairs))
  | some j =>
    let (pair, d1) ← glaze.draw.Draw.key d
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) pairs
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array Std.U8 32#usize))) v i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v1 j
    let v2 := index_mut_back1 pair
    let v3 := index_mut_back v2
    let pairs1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) pairs1
    let (v5, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array Std.U8 32#usize))) v4 j
    let (_, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v5 i
    let v6 := index_mut_back3 pair
    let v7 := index_mut_back2 v6
    let pairs2 := deref_mut_back1 v7
    ok (cont (iter1, d1, pairs2))

/-- [glaze_joined::keys::pieces]: loop 4:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pieces_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) (i : Std.Usize) :
  Result (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U8 32#usize)))))
  := do
  loop
    (fun (iter1, d1, pairs1) => keys.pieces_loop1_loop0.body i iter1 d1 pairs1)
    (iter, d, pairs)

/-- [glaze_joined::keys::pieces]: loop body 3:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pieces_loop1.body
  (row : rows.Row) (iter : core.ops.range.Range Std.Usize)
  (d : glaze.draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))))) (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array
    Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let (d1, pairs1) ←
      keys.pieces_loop1_loop0 { start := i, «end» := row.core.n } d pairs i
    ok (cont (iter1, d1, pairs1))

/-- [glaze_joined::keys::pieces]: loop 3:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pieces_loop1
  (row : rows.Row) (iter : core.ops.range.Range Std.Usize)
  (d : glaze.draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))))
  := do
  loop
    (fun (iter1, d1, pairs1) => keys.pieces_loop1.body row iter1 d1 pairs1)
    (iter, d, pairs)

/-- [glaze_joined::keys::pieces]: loop body 5:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.pieces_loop2.body
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize))))
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) (iter : core.ops.range.Range Std.Usize)
  (members : alloc.vec.Vec glaze.dealer.Member) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze.dealer.Member)) (alloc.vec.Vec glaze.dealer.Member))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done members)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) shares
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I64 256#usize))) v i
    let share ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
        core.clone.CloneI64) v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) shares
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I64 256#usize))) v2 i
    let rest ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
        core.clone.CloneI64) v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) pairs
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 32#usize))) v4 i
    let v6 ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
        core.clone.CloneU8) v5
    let members1 ←
      alloc.vec.Vec.push members
        ({ id := i, share, rest, scale := 1#i64, pairs := v6 } :
        glaze.dealer.Member)
    ok (cont (iter1, members1))

/-- [glaze_joined::keys::pieces]: loop 5:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.pieces_loop2
  (iter : core.ops.range.Range Std.Usize)
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize))))
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) (members : alloc.vec.Vec glaze.dealer.Member) :
  Result (alloc.vec.Vec glaze.dealer.Member)
  := do
  loop
    (fun (iter1, members1) => keys.pieces_loop2.body shares pairs iter1
      members1)
    (iter, members)

/-- [glaze_joined::keys::pieces]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.pieces
  (row : rows.Row) (seed : Array Std.U8 64#usize) :
  Result (glaze.fips.Public × (alloc.vec.Vec glaze.dealer.Member))
  := do
  let l ← glaze.params.Format.l row.core.format
  let k ← glaze.params.Format.k row.core.format
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/deal") s1
  let a ← glaze.dealer.piece_variances row.core
  let sampler ← glaze.nonce.Samplers.with_variances a l k
  let v :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.I64 256#usize))
      row.core.n
  let shares ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))) v
  let a1 := Array.repeat 256#usize 0#i64
  let i ← l + k
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 i
  let sum ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v1
  let (d1, shares1, sum1) ←
    keys.pieces_loop0 { start := 0#usize, «end» := row.core.n } l k d sampler
      shares sum
  let (a2, d2) ← glaze.draw.Draw.key d1
  let a3 ← ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a2
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) sum1
  let s2 := alloc.vec.Vec.deref v2
  let «public» ← glaze.fips.Public.of_key row.core.format a3 s2
  let a4 := Array.repeat 32#usize 0#u8
  let v3 ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a4
      row.core.n
  let v4 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec (core.clone.CloneArray
      32#usize core.clone.CloneU8)) v3 row.core.n
  let pairs ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))) v4
  let pairs1 ←
    keys.pieces_loop1 row { start := 0#usize, «end» := row.core.n } d2 pairs
  let members := alloc.vec.Vec.with_capacity glaze.dealer.Member row.core.n
  let members1 ←
    keys.pieces_loop2 { start := 0#usize, «end» := row.core.n } shares1 pairs1
      members
  ok («public», members1)

/-- [glaze_joined::keys::dealt]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.dealt_loop.body
  (f : form.Form) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U32)
  («public» : glaze.fips.Public) (members : alloc.vec.Vec glaze.dealer.Member)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec keys.Entry)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec keys.Entry))) (core.result.Result (glaze.fips.Public ×
    (alloc.vec.Vec (alloc.vec.Vec keys.Entry))) keys.Dealing))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok («public», all)))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let s := alloc.vec.Vec.deref members
    let r ←
      keys.entries { form := f, rows := v, sets := v1 } i1 «public» none s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let all1 ← alloc.vec.Vec.push all val
      ok (cont (iter1, all1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (glaze.fips.Public × (alloc.vec.Vec (alloc.vec.Vec keys.Entry)))
          (core.convert.FromSame keys.Dealing) residual
      ok (done r1)

/-- [glaze_joined::keys::dealt]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.dealt_loop
  (iter : core.ops.range.Range Std.Usize) (f : form.Form)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U32)
  («public» : glaze.fips.Public) (members : alloc.vec.Vec glaze.dealer.Member)
  (all : alloc.vec.Vec (alloc.vec.Vec keys.Entry)) :
  Result (core.result.Result (glaze.fips.Public × (alloc.vec.Vec (alloc.vec.Vec
    keys.Entry))) keys.Dealing)
  := do
  loop
    (fun (iter1, all1) => keys.dealt_loop.body f v v1 «public» members iter1
      all1)
    (iter, all)

/-- [glaze_joined::keys::dealt]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.dealt
  (list : keys.List) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (glaze.fips.Public × (alloc.vec.Vec (alloc.vec.Vec
    keys.Entry))) keys.Dealing)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      list.rows 0#usize
  let o ← keys.List.row list i
  let r ← core.option.Option.ok_or o keys.Dealing.Unsupported
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val.core.t != val.core.n
    then ok (core.result.Result.Err keys.Dealing.Unsupported)
    else
      let a := Array.repeat 64#usize 0#u8
      let seed ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let (a1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) seed
      let a2 ← keys.List.seed list fresh a1
      let seed1 := deref_mut_back a2
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) seed1
      let («public», members) ← keys.pieces val a3
      let i1 := alloc.vec.Vec.len list.rows
      let all := alloc.vec.Vec.with_capacity (alloc.vec.Vec keys.Entry) i1
      let i2 := alloc.vec.Vec.len list.rows
      keys.dealt_loop { start := 0#usize, «end» := i2 } list.form list.rows
        list.sets «public» members all
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (glaze.fips.Public × (alloc.vec.Vec (alloc.vec.Vec keys.Entry)))
      (core.convert.FromSame keys.Dealing) residual

/-- [glaze_joined::keys::deal]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.deal
  (list : keys.List) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (glaze.fips.Public × (alloc.vec.Vec (alloc.vec.Vec
    keys.Entry))) keys.Dealing)
  := do
  let s ← lift (Array.to_slice fresh)
  let b ← keys.blank s
  if b
  then ok (core.result.Result.Err keys.Dealing.Unsupported)
  else keys.dealt list fresh

/-- [glaze_joined::keys::design]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.design_loop.body
  (kappa : zeroize.Zeroizing (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kappa
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.cast .I32 i)
    let a1 ← Array.update out t i1
    ok (cont (iter1, a1))

/-- [glaze_joined::keys::design]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.design_loop
  (iter : core.ops.range.Range Std.Usize)
  (kappa : zeroize.Zeroizing (Array Std.I64 256#usize))
  (out : Array Std.I32 128#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, out1) => keys.design_loop.body kappa iter1 out1)
    (iter, out)

/-- [glaze_joined::keys::design]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.design
  (row : rows.Row) (rest : glaze.key.Rest) :
  Result (core.result.Result (Array Std.I32 128#usize) glaze.key.KeyCheck)
  := do
  let f ← rows.follows row
  let r ← keys.verdict row f.check rest
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let kappa ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) val
    let out := Array.repeat 128#usize 0#i32
    let b ← keys.thin row rest
    if b
    then ok (core.result.Result.Err glaze.key.KeyCheck.Length)
    else
      let i ← glaze.ring.N / 2#usize
      let out1 ← keys.design_loop { start := 0#usize, «end» := i } kappa out
      ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.I32 128#usize) (core.convert.FromSame glaze.key.KeyCheck)
      residual

/-- [glaze_joined::keys::tested]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.tested_loop0.body
  (i : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i1 =>
    let i2 ← Array.index_usize a i1
    let i3 ← glaze.fixed.mul_shift i2 i 96#u32
    let a1 ← Array.update a i1 i3
    ok (cont (iter1, a1))

/-- [glaze_joined::keys::tested]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.tested_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.I128)
  (a : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, a1) => keys.tested_loop0.body i iter1 a1)
    (iter, a)

/-- [glaze_joined::keys::tested]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.tested_loop1.body
  (i : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i1 =>
    let i2 ← Array.index_usize a i1
    let i3 ← glaze.fixed.mul_shift i2 i 96#u32
    let a1 ← Array.update a i1 i3
    ok (cont (iter1, a1))

/-- [glaze_joined::keys::tested]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.tested_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.I128)
  (a : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, a1) => keys.tested_loop1.body i iter1 a1)
    (iter, a)

/-- [glaze_joined::keys::tested]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.tested
  (row : rows.Row) (rest : glaze.key.Rest) :
  Result (core.result.Result glaze.key.Tested glaze.key.KeyCheck)
  := do
  let follows ← rows.follows row
  let i ← grid.bits row
  if i > 0#u32
  then
    let r ← grid.test row.core follows.check rest
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← keys.thin row val.rest
      if b
      then ok (core.result.Result.Err glaze.key.KeyCheck.Length)
      else
        let a ←
          keys.tested_loop0 { start := 0#usize, «end» := glaze.ring.N }
            follows.root val.inverse
        ok (core.result.Result.Ok { val with inverse := a })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        glaze.key.Tested (core.convert.FromSame glaze.key.KeyCheck) residual
  else
    let r ← glaze.key.test row.core follows.check rest
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← keys.thin row val.rest
      if b
      then ok (core.result.Result.Err glaze.key.KeyCheck.Length)
      else
        let a ←
          keys.tested_loop1 { start := 0#usize, «end» := glaze.ring.N }
            follows.root val.inverse
        ok (core.result.Result.Ok { val with inverse := a })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        glaze.key.Tested (core.convert.FromSame glaze.key.KeyCheck) residual

/-- [glaze_joined::keys::open_entry::{impl core::ops::function::FnOnce<(glaze::key::KeyCheck,), glaze_joined::keys::Load> for glaze_joined::keys::open_entry::{closure}}::call_once]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.open_entry.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckLoad.call_once
  (c : keys.open_entry.closure) (tupled_args : glaze.key.KeyCheck) :
  Result keys.Load
  := do
  ok keys.Load.Faulty

/-- Trait implementation: [glaze_joined::keys::open_entry::{impl core::ops::function::FnOnce<(glaze::key::KeyCheck,), glaze_joined::keys::Load> for glaze_joined::keys::open_entry::{closure}}]
    Source: 'glaze/joined/src/keys.rs' -/
@[reducible]
def _root_.glaze_joined.keys.open_entry.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckLoad :
  core.ops.function.FnOnce keys.open_entry.closure glaze.key.KeyCheck keys.Load
  := {
  call_once :=
    keys.open_entry.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckLoad.call_once
}

/-- [glaze_joined::keys::open_entry]: loop body 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.open_entry_loop0.body
  (a : Array Std.U8 64#usize) (made : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some i =>
    let i1 ← Array.index_usize made i
    let i2 ← Array.index_usize a i
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [glaze_joined::keys::open_entry]: loop 0:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.open_entry_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (made : Array Std.U8 64#usize) (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => keys.open_entry_loop0.body a made iter1 differ1)
    (iter, differ)

/-- [glaze_joined::keys::open_entry]: loop body 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.open_entry_loop1.body
  (a : Array Std.I32 128#usize) (tested : glaze.key.Tested)
  (iter : core.ops.range.Range Std.Usize) (other : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64)
    (glaze.key.Tested × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tested, other))
  | some t =>
    let i ← Array.index_usize tested.kappa t
    let i1 ← Array.index_usize a t
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (i ^^^ i2)
    let other1 ← lift (other ||| i3)
    ok (cont (iter1, other1))

/-- [glaze_joined::keys::open_entry]: loop 1:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.open_entry_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (tested : glaze.key.Tested) (other : Std.I64) :
  Result (glaze.key.Tested × Std.I64)
  := do
  loop
    (fun (iter1, other1) => keys.open_entry_loop1.body a tested iter1 other1)
    (iter, other)

/-- [glaze_joined::keys::open_entry]: loop body 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.open_entry_loop2.body
  (a : Array Std.U8 64#usize) (made : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i =>
    let i1 ← Array.index_usize made i
    let i2 ← Array.index_usize a i
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [glaze_joined::keys::open_entry]: loop 2:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.open_entry_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (made : Array Std.U8 64#usize) (differ : Std.U8) :
  Result Unit
  := do
  loop
    (fun (iter1, differ1) => keys.open_entry_loop2.body a made iter1 differ1)
    (iter, differ)

/-- [glaze_joined::keys::open_entry]: loop body 3:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keys.open_entry_loop3.body
  (a : Array Std.I32 128#usize) (tested : glaze.key.Tested)
  (iter : core.ops.range.Range Std.Usize) (other : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64)
    (glaze.key.Tested × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tested, other))
  | some t =>
    let i ← Array.index_usize tested.kappa t
    let i1 ← Array.index_usize a t
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (i ^^^ i2)
    let other1 ← lift (other ||| i3)
    ok (cont (iter1, other1))

/-- [glaze_joined::keys::open_entry]: loop 3:
    Source: 'glaze/joined/src/keys.rs' -/
@[rust_loop]
def _root_.glaze_joined.keys.open_entry_loop3
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (tested : glaze.key.Tested) (other : Std.I64) :
  Result (glaze.key.Tested × Std.I64)
  := do
  loop
    (fun (iter1, other1) => keys.open_entry_loop3.body a tested iter1 other1)
    (iter, other)

/-- [glaze_joined::keys::open_entry]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.open_entry
  (g : Array Std.U8 64#usize) (list : keys.List) (e : keys.Entry)
  (sealed : Bool) :
  Result ((core.result.Result keys.Key keys.Load) × keys.Entry)
  := do
  let o ← keys.List.row list e.row
  let r ← core.option.Option.ok_or o keys.Load.Unlisted
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len e.share
    let i1 := alloc.vec.Vec.len e.rest
    let i2 := alloc.vec.Vec.len e.pairs
    let b ←
      core.cmp.PartialEq.ne.trait_default form.Form.Insts.CoreCmpPartialEqForm
        e.form val.form
    if b
    then ok (core.result.Result.Err keys.Load.Unlisted, e)
    else
      if sealed
      then
        let i3 ← Array.index_usize val.groups 0#usize
        if i3 > 0#i64
        then ok (core.result.Result.Err keys.Load.Unlisted, e)
        else
          let s := alloc.vec.Vec.deref e.set
          let b1 ← keys.List.serves list val s
          if b1
          then
            let s1 := alloc.vec.Vec.deref e.set
            let b2 ←
              keys.sized val s1 e.id (Array.make 3#usize [ i, i1, i2 ]) e.scale
            if b2
            then
              let made ← keys.digest g val e
              let differ ←
                keys.open_entry_loop0 { start := 0#usize, «end» := 64#usize }
                  e.digest made 0#u8
              let b3 ← ct.open core.core.marker.CopyBool (differ != 0#u8)
              if b3
              then ok (core.result.Result.Err keys.Load.Damaged, e)
              else
                let s2 := alloc.vec.Vec.deref e.share
                let s3 := alloc.vec.Vec.deref e.rest
                let i4 ← keys.STORED
                let b4 ← keys.bad_share val s2 s3 i4
                if b4
                then ok (core.result.Result.Err keys.Load.Faulty, e)
                else
                  let s4 := alloc.vec.Vec.deref e.pairs
                  let s5 := alloc.vec.Vec.deref e.set
                  let b5 ← keys.keys_apart s4 s5 e.id
                  if b5
                  then
                    let (v, v1) ←
                      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                        (Array Std.I64 256#usize)) e.rest
                    let r1 ← keys.tested val { x := v, scale := e.scale }
                    let r2 ←
                      core.result.Result.map_err
                        keys.open_entry.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckLoad
                        r1 ()
                    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
                    match cf1 with
                    | core.ops.control_flow.ControlFlow.Continue val1 =>
                      let i5 ← glaze.ring.N / 2#usize
                      let (tested, other) ←
                        keys.open_entry_loop1 { start := 0#usize, «end» := i5 }
                          e.kappa val1 0#i64
                      let b6 ←
                        ct.open core.core.marker.CopyBool (other != 0#i64)
                      if b6
                      then
                        ok (core.result.Result.Err keys.Load.Faulty,
                          { e with rest := v1 })
                      else
                        let (share, v2) ←
                          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                            (Array Std.I64 256#usize)) e.share
                        let (pairs, v3) ←
                          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                            (Array Std.U8 32#usize)) e.pairs
                        let set ←
                          alloc.vec.CloneVec.clone core.clone.CloneUsize e.set
                        ok (core.result.Result.Ok
                          {
                            id := e.id,
                            share,
                            scale := e.scale,
                            tested,
                            row := e.row,
                            form := val.form,
                            pairs,
                            set,
                            group := g
                          }, { e with share := v2, rest := v1, pairs := v3 })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r3 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          keys.Key (core.convert.FromSame keys.Load) residual
                      ok (r3, { e with rest := v1 })
                  else ok (core.result.Result.Err keys.Load.Faulty, e)
            else ok (core.result.Result.Err keys.Load.Unlisted, e)
          else ok (core.result.Result.Err keys.Load.Unlisted, e)
      else
        let s := alloc.vec.Vec.deref e.set
        let b1 ← keys.List.serves list val s
        if b1
        then
          let s1 := alloc.vec.Vec.deref e.set
          let b2 ←
            keys.sized val s1 e.id (Array.make 3#usize [ i, i1, i2 ]) e.scale
          if b2
          then
            let made ← keys.digest g val e
            keys.open_entry_loop2 { start := 0#usize, «end» := 64#usize }
              e.digest made 0#u8
            let s2 := alloc.vec.Vec.deref e.share
            let s3 := alloc.vec.Vec.deref e.rest
            let i3 ← keys.STORED
            let b3 ← keys.bad_share val s2 s3 i3
            if b3
            then ok (core.result.Result.Err keys.Load.Faulty, e)
            else
              let s4 := alloc.vec.Vec.deref e.pairs
              let s5 := alloc.vec.Vec.deref e.set
              let b4 ← keys.keys_apart s4 s5 e.id
              if b4
              then
                let (v, v1) ←
                  core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array
                    Std.I64 256#usize)) e.rest
                let r1 ← keys.tested val { x := v, scale := e.scale }
                let r2 ←
                  core.result.Result.map_err
                    keys.open_entry.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckLoad
                    r1 ()
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let i4 ← glaze.ring.N / 2#usize
                  let (tested, other) ←
                    keys.open_entry_loop3 { start := 0#usize, «end» := i4 }
                      e.kappa val1 0#i64
                  let b5 ← ct.open core.core.marker.CopyBool (other != 0#i64)
                  if b5
                  then
                    ok (core.result.Result.Err keys.Load.Faulty,
                      { e with rest := v1 })
                  else
                    let (share, v2) ←
                      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                        (Array Std.I64 256#usize)) e.share
                    let (pairs, v3) ←
                      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                        (Array Std.U8 32#usize)) e.pairs
                    let set ←
                      alloc.vec.CloneVec.clone core.clone.CloneUsize e.set
                    ok (core.result.Result.Ok
                      {
                        id := e.id,
                        share,
                        scale := e.scale,
                        tested,
                        row := e.row,
                        form := val.form,
                        pairs,
                        set,
                        group := g
                      }, { e with share := v2, rest := v1, pairs := v3 })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      keys.Key (core.convert.FromSame keys.Load) residual
                  ok (r3, { e with rest := v1 })
              else ok (core.result.Result.Err keys.Load.Faulty, e)
          else ok (core.result.Result.Err keys.Load.Unlisted, e)
        else ok (core.result.Result.Err keys.Load.Unlisted, e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keys.Key (core.convert.FromSame keys.Load) residual
    ok (r1, e)

/-- [glaze_joined::keys::load]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.load
  (g : Array Std.U8 64#usize) (list : keys.List) (e : keys.Entry) :
  Result (core.result.Result keys.Key keys.Load)
  := do
  let (r, _) ← keys.open_entry g list e true
  ok r

/-- [glaze_joined::keys::checked]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.checked
  (g : Array Std.U8 64#usize) (list : keys.List) (e : keys.Entry) :
  Result (core.result.Result keys.Key keys.Load)
  := do
  let (r, _) ← keys.open_entry g list e false
  ok r

/-- [glaze_joined::keys::boxed]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.boxed
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  match centre with
  | none => ok none
  | some _ => ok centre

/-- [glaze_joined::keys::group]:
    Source: 'glaze/joined/src/keys.rs' -/
def _root_.glaze_joined.keys.group
  («public» : glaze.fips.Public)
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (installed : install.Installed) :
  Result (core.result.Result keys.Group keys.Dealing)
  := do
  let i ← Array.index_usize installed.name 0#usize
  let o ← rows.formed i installed.form
  let r ← core.option.Option.ok_or o keys.Dealing.Unsupported
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 installed.tr
        «public».tr
    if b
    then ok (core.result.Result.Err keys.Dealing.Unsupported)
    else
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.ne (Array.Insts.CoreCmpPartialEqArray
          256#usize core.cmp.PartialEqI64) installed.t0 «public».t0
      if b1
      then ok (core.result.Result.Err keys.Dealing.Unsupported)
      else
        let b2 ← keys.key_fits val «public»
        if b2
        then
          let b3 ← keys.given_fits val centre
          if b3
          then
            let follows ← rows.follows val
            let digest ← glaze.session.key_name «public»
            let samplers ← glaze.nonce.Samplers.new follows.score
            let centre1 ← keys.boxed centre
            ok (core.result.Result.Ok
              {
                row := val,
                follows,
                «public»,
                digest,
                steering := installed.table,
                «name» := installed.name,
                samplers,
                centre := centre1
              })
          else ok (core.result.Result.Err keys.Dealing.Unsupported)
        else ok (core.result.Result.Err keys.Dealing.Unsupported)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keys.Group (core.convert.FromSame keys.Dealing) residual

end glaze_joined
