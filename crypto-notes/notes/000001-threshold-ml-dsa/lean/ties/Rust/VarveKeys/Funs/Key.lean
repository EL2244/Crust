-- Written by code/translate.sh from the crate varve-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.VarveKeys.Types
import Rust.VarveKeys.Ext
import Rust.VarveKeys.Funs.Ring
import Rust.VarveKeys.Funs.Secret
import Rust.VarveKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_keys

variable [X : Ext]

/-- [varve_keys::key::{varve_keys::key::Key}::new]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.new
  (sid : Array Std.U8 48#usize) (run : Array Std.U8 48#usize)
  (view : Std.Usize) (vector : Slice Std.U16) (rho : Array Std.U8 32#usize)
  (offset : Slice Std.U16) :
  Result key.Key
  := do
  let ek ← varve.open.packed vector
  let s ← lift (Array.to_slice rho)
  let ek1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ek s
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU16 offset
  ok { sid, run, view, ek := ek1, offset := v }

/-- [varve_keys::key::{impl core::clone::Clone for varve_keys::key::Key}::clone]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.Insts.CoreCloneClone.clone (self : key.Key) : Result key.Key := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.sid
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.run
  let i ← lift (core.clone.impls.CloneUsize.clone self.view)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.ek
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.offset
  ok { sid := a, run := a1, view := i, ek := v, offset := v1 }

/-- Trait implementation: [varve_keys::key::{impl core::clone::Clone for varve_keys::key::Key}]
    Source: 'varve-keys/src/key.rs' -/
@[reducible]
def _root_.varve_keys.key.Key.Insts.CoreCloneClone : core.clone.Clone key.Key := {
  clone := key.Key.Insts.CoreCloneClone.clone
}

/-- [varve_keys::key::{varve_keys::key::Keys}::root]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Keys.root (self : key.Keys) : Result (Array Std.U8 48#usize) := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      48#usize)) self.tree 1#usize
  hash.keys_root self.sid self.run a

/-- [varve_keys::key::leaf]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.leaf (key1 : Option key.Key) : Result (alloc.vec.Vec Std.U8) := do
  match key1 with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some key2 =>
    let s := alloc.vec.Vec.deref key2.ek
    let out ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
        Std.U8) s
    let s1 := alloc.vec.Vec.deref key2.offset
    varve.field.pack s1 out

/-- [varve_keys::key::{varve_keys::key::Keys}::new]: loop body 0:
    Source: 'varve-keys/src/key.rs' -/
@[rust_loop_body]
def _root_.varve_keys.key.Keys.new_loop.body
  (setup : varve.setup.Setup) (run : Array Std.U8 48#usize)
  (keys : alloc.vec.Vec (Option key.Key))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (varve.setup.Setup × (alloc.vec.Vec (Array Std.U8
    48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (setup, leaves))
  | some rank =>
    let i ← varve.setup.Plan.keyed setup.plan rank
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        key.Key)) keys rank
    let v ← key.leaf o1
    let s := alloc.vec.Vec.deref v
    let a ← hash.key_leaf run i s
    let leaves1 ← alloc.vec.Vec.push leaves a
    ok (cont (iter1, leaves1))

/-- [varve_keys::key::{varve_keys::key::Keys}::new]: loop 0:
    Source: 'varve-keys/src/key.rs' -/
@[rust_loop]
def _root_.varve_keys.key.Keys.new_loop
  (iter : core.ops.range.Range Std.Usize) (setup : varve.setup.Setup)
  (run : Array Std.U8 48#usize) (keys : alloc.vec.Vec (Option key.Key))
  (leaves : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (varve.setup.Setup × (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, leaves1) => key.Keys.new_loop.body setup run keys iter1
      leaves1)
    (iter, leaves)

/-- [varve_keys::key::{varve_keys::key::Keys}::new]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Keys.new
  (setup : varve.setup.Setup) (run : Array Std.U8 48#usize)
  (keys : alloc.vec.Vec (Option key.Key)) :
  Result key.Keys
  := do
  let i := alloc.vec.Vec.len keys
  let (setup1, leaves) ←
    key.Keys.new_loop { start := 0#usize, «end» := i } setup run keys
      (alloc.vec.Vec.new (Array Std.U8 48#usize))
  let s := alloc.vec.Vec.deref leaves
  let v ← varve.tree.build s
  ok { sid := setup1.sid, run, keys, tree := v }

/-- [varve_keys::key::SEALED]
    Source: 'varve-keys/src/key.rs' -/
@[global_simps, irreducible]
def _root_.varve_keys.key.SEALED : Result Std.Usize := do
  let i ← varve.wire.CAPSULE + 32#usize
  i + 32#usize

/-- [varve_keys::key::VECTOR_BYTES]
    Source: 'varve-keys/src/key.rs' -/
@[global_simps, irreducible]
def _root_.varve_keys.key.VECTOR_BYTES : Result Std.Usize := varve.wire.CAPSULE - 32#usize

/-- [varve_keys::key::{varve_keys::key::Keys}::path]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Keys.path
  (self : key.Keys) (rank : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  let i := alloc.vec.Vec.len self.keys
  if rank >= i
  then ok (alloc.vec.Vec.new (Array Std.U8 48#usize))
  else let s := alloc.vec.Vec.deref self.tree
       varve.tree.path s rank

/-- [varve_keys::key::{varve_keys::key::Keys}::top]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Keys.top (self : key.Keys) : Result (Array Std.U8 48#usize) := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
    48#usize)) self.tree 1#usize

/-- [varve_keys::key::unkeyed]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.unkeyed
  (setup : varve.setup.Setup) (keys_root : Array Std.U8 48#usize)
  (run : Array Std.U8 48#usize) (leaf : Slice Std.U8)
  (path : Slice (Array Std.U8 48#usize)) :
  Result (Option (Option key.Key))
  := do
  let b ← core.slice.Slice.is_empty leaf
  if b
  then
    let i := Slice.len path
    if i = 1#usize
    then
      let a ← Slice.index_usize path 0#usize
      let a1 ← hash.keys_root setup.sid run a
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 keys_root
      if b1
      then ok (some none)
      else ok none
    else ok none
  else ok none

/-- [varve_keys::key::from_path]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.from_path
  (setup : varve.setup.Setup) (keys_root : Array Std.U8 48#usize)
  (run : Array Std.U8 48#usize) (view : Std.U64) (leaf : Slice Std.U8)
  (path : Slice (Array Std.U8 48#usize)) :
  Result (Option (Option key.Key))
  := do
  let i ← lift (UScalar.cast .U64 setup.plan.views)
  if view > i
  then key.unkeyed setup keys_root run leaf path
  else
    let view1 ← lift (UScalar.cast .Usize view)
    let o ← varve.setup.Plan.rank setup.plan view1
    match o with
    | none => key.unkeyed setup keys_root run leaf path
    | some rank =>
      let a ← hash.key_leaf run view1 leaf
      let o1 ← varve.tree.climb setup.plan.count rank a path
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a1 ← hash.keys_root setup.sid run val
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1
            keys_root
        if b
        then ok none
        else
          let b1 ← core.slice.Slice.is_empty leaf
          if b1
          then ok (some none)
          else
            let i1 := Slice.len leaf
            if i1 < varve.wire.CAPSULE
            then ok none
            else
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) leaf
                  { «end» := varve.wire.CAPSULE }
              let b2 ← varve.ext.kem_key_valid s
              if b2
              then
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    leaf { start := varve.wire.CAPSULE }
                let o2 ← varve.field.unpack s1 varve.setup.TAIL
                let cf1 ←
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let s2 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                      leaf { «end» := varve.wire.CAPSULE }
                  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                  ok (some (some
                    {
                      sid := setup.sid,
                      run,
                      view := view1,
                      ek := v,
                      offset := val1
                    }))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    (Option key.Key) residual
              else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (Option key.Key) residual

/-- [varve_keys::key::{varve_keys::key::Key}::serves]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.serves
  (self : key.Key) (setup : varve.setup.Setup) (open_up_to : Std.U64) :
  Result Bool
  := do
  let s ← lift (Array.to_slice self.sid)
  let s1 ← lift (Array.to_slice setup.sid)
  let b ← varve.wire.same s s1
  if b
  then let i ← lift (UScalar.cast .U64 self.view)
       ok (i > open_up_to)
  else ok false

/-- [varve_keys::key::masked]: loop body 0:
    Source: 'varve-keys/src/key.rs' -/
@[rust_loop_body]
def _root_.varve_keys.key.masked_loop.body
  (message : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize message i
    let i2 ← Array.index_usize out i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [varve_keys::key::masked]: loop 0:
    Source: 'varve-keys/src/key.rs' -/
@[rust_loop]
def _root_.varve_keys.key.masked_loop
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => key.masked_loop.body message iter1 out1)
    (iter, out)

/-- [varve_keys::key::masked]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.masked
  (shared : Array Std.U8 32#usize) (tag : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let out ← hash.mask shared tag
  key.masked_loop { start := 0#usize, «end» := 32#usize } message out

/-- [varve_keys::key::{varve_keys::key::Key}::wrap]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.wrap
  (self : key.Key) (label : Slice Std.U8) (message : Array Std.U8 32#usize)
  (capsule : Slice Std.U8) (shared : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let tag ← hash.tag self.run self.view shared label capsule message
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 capsule
  let s ← lift (Array.to_slice tag)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice tag)
  let s2 ← lift (Array.to_slice message)
  let a ← key.masked shared s1 s2
  let s3 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3

/-- [varve_keys::key::{varve_keys::key::Key}::seal]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.seal
  (self : key.Key) (setup : varve.setup.Setup) (label : Slice Std.U8)
  (message : Array Std.U8 32#usize) (open_up_to : Std.U64)
  (coins : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← key.Key.serves self setup open_up_to
  if b
  then
    let s := alloc.vec.Vec.deref self.ek
    let o ← varve.ext.encapsulate s coins
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (capsule, shared) := val
      let s1 := alloc.vec.Vec.deref capsule
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) shared
      let v ← key.Key.wrap self label message s1 a
      ok (some v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
  else ok none

/-- [varve_keys::key::{varve_keys::key::Key}::seal_with]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.seal_with
  (self : key.Key) (setup : varve.setup.Setup) (label : Slice Std.U8)
  (message : Array Std.U8 32#usize) (open_up_to : Std.U64)
  (capsule : Slice Std.U8) (shared : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← key.Key.serves self setup open_up_to
  if b
  then let v ← key.Key.wrap self label message capsule shared
       ok (some v)
  else ok none

/-- [varve_keys::key::{varve_keys::key::Key}::released]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.released
  (self : key.Key) (value : Slice Std.U16) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let i := Slice.len value
  let i1 ← varve.setup.WIDTH + varve.setup.TAIL
  if i != i1
  then ok none
  else
    let out ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.offset
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16) value
        { start := varve.setup.WIDTH }
    let s2 ← varve.field.add_assign s s1
    let out1 := deref_mut_back s2
    ok (some out1)

/-- [varve_keys::key::{varve_keys::key::Key}::open]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Key.open
  (self : key.Key) (candidate : Slice Std.U16) :
  Result (Option key.Opened)
  := do
  let o ← secret.unpack candidate
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
    let s1 ← ring.ntt s
    let i ← key.VECTOR_BYTES
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        self.ek { «end» := i }
    let o1 ← varve.field.unpack s2 ring.VECTOR
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut val1)
      let i1 ← key.VECTOR_BYTES
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) self.ek { start := i1 }
      let val2 := deref_mut_back s1
      let s5 := alloc.vec.Vec.deref val2
      let v ← ring.matrix_times s4 s5
      let s6 := alloc.vec.Vec.deref v
      let s7 ← varve.field.sub_assign s3 s6
      let val3 := deref_mut_back1 s7
      let (s8, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut val3)
      let s9 ← ring.inverse_ntt s8
      let val4 := deref_mut_back2 s9
      let s10 := alloc.vec.Vec.deref val4
      let b ← secret.short s10
      if b
      then
        let s11 := alloc.vec.Vec.deref val2
        let dk ← varve.open.packed s11
        let s12 := alloc.vec.Vec.deref self.ek
        let dk1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 dk s12
        let s13 := alloc.vec.Vec.deref self.ek
        let a ← hash.key_hash s13
        let s14 ← lift (Array.to_slice a)
        let dk2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 dk1 s14
        let v1 ← varve.open.packed candidate
        let s15 := alloc.vec.Vec.deref v1
        let a1 ← hash.reject self.run self.view s15
        let s16 ← lift (Array.to_slice a1)
        let dk3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 dk2 s16
        let k ← key.Key.Insts.CoreCloneClone.clone self
        ok (some { key := k, dk := dk3 })
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        key.Opened residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      key.Opened residual

/-- [varve_keys::key::{varve_keys::key::Opened}::unseal]:
    Source: 'varve-keys/src/key.rs' -/
def _root_.varve_keys.key.Opened.unseal
  (self : key.Opened) (label : Slice Std.U8) (sealed : Slice Std.U8) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let i := Slice.len sealed
  let i1 ← key.SEALED
  if i != i1
  then ok none
  else
    let capsule ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sealed
        { «end» := varve.wire.CAPSULE }
    let i2 ← varve.wire.CAPSULE + 32#usize
    let tag ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sealed { start := varve.wire.CAPSULE, «end» := i2 }
    let s := alloc.vec.Vec.deref self.dk
    let o ← varve.ext.decapsulate s capsule
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val
      let i3 ← varve.wire.CAPSULE + 32#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sealed
          { start := i3 }
      let message ← key.masked a tag s1
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val
      let expected ←
        hash.tag self.key.run self.key.view a1 label capsule message
      let s2 ← lift (Array.to_slice expected)
      let b ← varve.wire.same s2 tag
      if b
      then ok (some message)
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Array Std.U8 32#usize) residual

end varve_keys
