-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
import Rust.ChainBoard.Ext
import Rust.ChainBoard.Funs.Board
import Rust.ChainBoard.Funs.CoreSrcOpsRange
import Rust.ChainBoard.Funs.CoreSrcOption
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : Ext]

/-- [chain_prepared::posts::digest]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.digest (signed : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  hash.head signed

/-- [chain_prepared::posts::end]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.end
  (bytes1 : Slice Std.U8) («at» : Std.Usize) : Result (Option Std.Usize) := do
  let i := Slice.len bytes1
  if i < 4#usize
  then ok none
  else
    let i1 := Slice.len bytes1
    let i2 ← i1 - 4#usize
    if «at» > i2
    then ok none
    else
      let len ← varve.wire.length_at bytes1 «at»
      let i3 := Slice.len bytes1
      let i4 ← i3 - «at»
      let i5 ← i4 - 4#usize
      if len > i5
      then ok none
      else let i6 ← «at» + 4#usize
           let i7 ← i6 + len
           ok (some i7)

/-- [chain_prepared::posts::push_sized]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.push_sized
  (out : alloc.vec.Vec Std.U8) (bytes1 : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len bytes1
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 bytes1

/-- [chain_prepared::posts::split]: loop body 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.posts.split_loop.body
  (reply : Slice Std.U8) (parts1 : alloc.vec.Vec bytes.bytes.Bytes)
  («at» : Std.Usize) (whole : Bool) :
  Result (ControlFlow ((alloc.vec.Vec bytes.bytes.Bytes) × Std.Usize × Bool)
    ((alloc.vec.Vec bytes.bytes.Bytes) × Bool))
  := do
  if whole
  then
    let i := Slice.len reply
    if «at» < i
    then
      let o ← posts.end reply «at»
      match o with
      | none => ok (cont (parts1, «at», false))
      | some «to» =>
        let i1 ← «at» + 4#usize
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
            { start := i1, «end» := «to» }
        let b ← bytes.bytes.Bytes.copy_from_slice s
        let parts2 ← alloc.vec.Vec.push parts1 b
        ok (cont (parts2, «to», true))
    else ok (done (parts1, true))
  else ok (done (parts1, false))

/-- [chain_prepared::posts::split]: loop 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop]
def _root_.chain_prepared.posts.split_loop
  (reply : Slice Std.U8) (parts1 : alloc.vec.Vec bytes.bytes.Bytes)
  («at» : Std.Usize) (whole : Bool) :
  Result ((alloc.vec.Vec bytes.bytes.Bytes) × Bool)
  := do
  loop
    (fun (parts2, at1, whole1) => posts.split_loop.body reply parts2 at1
      whole1)
    (parts1, «at», whole)

/-- [chain_prepared::posts::split]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.split
  (reply : Slice Std.U8) :
  Result (Option (bytes.bytes.Bytes × (alloc.vec.Vec bytes.bytes.Bytes)))
  := do
  let o ← varve.log.cut reply 0#u16
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, _) := val
    let (parts1, whole) ←
      posts.split_loop reply (alloc.vec.Vec.new bytes.bytes.Bytes) s.to true
    if whole
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := s.to }
      let b ← bytes.bytes.Bytes.copy_from_slice s1
      ok (some (b, parts1))
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (bytes.bytes.Bytes × (alloc.vec.Vec bytes.bytes.Bytes)) residual

/-- [chain_prepared::posts::fits]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.fits
  (setup : varve.setup.Setup) (post : board.Post) (signed : Slice Std.U8) :
  Result Bool
  := do
  let o ← posts.end signed 0#usize
  match o with
  | none => ok false
  | some head =>
    if head < 6#usize
    then ok false
    else
      let i ← Slice.index_usize signed 5#usize
      let count ← lift (core.convert.num.FromUsizeU8.from i)
      let i1 := Slice.len signed
      let i2 ← lift (UScalar.cast .Usize post.size)
      if i1 = i2
      then
        let o1 ← posts.end signed head
        let i3 := Slice.len signed
        let b ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            core.cmp.PartialEqUsize o1 (some i3)
        if b
        then
          let i4 ← Slice.index_usize signed 4#usize
          if i4 = post.step
          then
            if count = 0#usize
            then
              let i5 ← head - 6#usize
              let i6 ← varve.wire.DIGEST * count
              ok (i5 >= i6)
            else
              if count = setup.n
              then
                let i5 ← board.max_part setup post.step
                if i5 > 0#usize
                then
                  let i6 ← head - 6#usize
                  let i7 ← varve.wire.DIGEST * count
                  ok (i6 >= i7)
                else ok false
              else ok false
          else ok false
        else ok false
      else ok false

/-- [chain_prepared::posts::part]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.part
  (signed : Slice Std.U8) (j : Std.U16) :
  Result (Option (Array Std.U8 48#usize))
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let i2 ← varve.wire.DIGEST * i1
  let «at» ← 6#usize + i2
  let i3 ← «at» + varve.wire.DIGEST
  let i4 := Slice.len signed
  if i3 <= i4
  then
    let i5 ← Slice.index_usize signed 5#usize
    let i6 ← lift (core.convert.num.FromU16U8.from i5)
    if j <= i6
    then let a ← varve.wire.digest_at signed «at»
         ok (some a)
    else ok none
  else ok none

/-- [chain_prepared::posts::bundle_digest]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.bundle_digest
  (bundle : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  hash.bundle bundle

/-- [chain_prepared::posts::bundle]: loop body 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.posts.bundle_loop.body
  (parts1 : Slice bytes.bytes.Bytes) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize parts1 i
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    let out1 ← posts.push_sized out s
    ok (cont (iter1, out1))

/-- [chain_prepared::posts::bundle]: loop 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop]
def _root_.chain_prepared.posts.bundle_loop
  (iter : core.ops.range.Range Std.Usize) (parts1 : Slice bytes.bytes.Bytes)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => posts.bundle_loop.body parts1 iter1 out1)
    (iter, out)

/-- [chain_prepared::posts::bundle]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.bundle
  (parts1 : Slice bytes.bytes.Bytes) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len parts1
  posts.bundle_loop { start := 0#usize, «end» := i } parts1 (alloc.vec.Vec.new
    Std.U8)

/-- [chain_prepared::posts::owed]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.owed
  (bundle : Slice Std.U8) («at» : Std.Usize) (signed : Slice Std.U8)
  (reader : Std.U16) (most : Std.Usize) :
  Result (Option (Std.Usize × (Array Std.U8 48#usize)))
  := do
  let o ← posts.end bundle «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← «at» + 4#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bundle { start := i, «end» := val }
    let digest ← varve.log.part_digest s
    let o1 ← posts.part signed reader
    let named ←
      match o1 with
      | none =>
        do
        let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        varve.log.part_digest s1
      | some named1 => ok named1
    let i1 ← val - «at»
    let i2 ← i1 - 4#usize
    if i2 > most
    then ok none
    else
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 digest named
      if b
      then ok none
      else ok (some (val, digest))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.Usize × (Array Std.U8 48#usize)) residual

/-- [chain_prepared::posts::unbundle]: loop body 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.posts.unbundle_loop.body
  (bundle : bytes.bytes.Bytes) (signed : Slice Std.U8) (readers : Std.U128)
  (most : Std.Usize) (iter : core.ops.range.Range Std.U16)
  (parts1 : alloc.vec.Vec ((Array Std.U8 48#usize) × bytes.bytes.Bytes))
  («at» : Std.Usize) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec ((Array
    Std.U8 48#usize) × bytes.bytes.Bytes)) × Std.Usize × Bool) ((alloc.vec.Vec
    ((Array Std.U8 48#usize) × bytes.bytes.Bytes)) × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (parts1, «at», valid))
  | some reader =>
    if valid
    then
      let i ← board.only reader
      let i1 ← lift (readers &&& i)
      if i1 != 0#u128
      then
        let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bundle
        let o1 ← posts.owed s «at» signed reader most
        match o1 with
        | none => ok (cont (iter1, parts1, «at», false))
        | some p =>
          let («to», digest) := p
          let i2 ← «at» + 4#usize
          let b ←
            bytes.bytes.Bytes.slice
              (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize)
              bundle { start := i2, «end» := «to» }
          let parts2 ← alloc.vec.Vec.push parts1 (digest, b)
          ok (cont (iter1, parts2, «to», true))
      else ok (cont (iter1, parts1, «at», true))
    else ok (cont (iter1, parts1, «at», false))

/-- [chain_prepared::posts::unbundle]: loop 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop]
def _root_.chain_prepared.posts.unbundle_loop
  (iter : core.ops.range.Range Std.U16) (bundle : bytes.bytes.Bytes)
  (signed : Slice Std.U8) (readers : Std.U128) (most : Std.Usize)
  (parts1 : alloc.vec.Vec ((Array Std.U8 48#usize) × bytes.bytes.Bytes))
  («at» : Std.Usize) (valid : Bool) :
  Result ((alloc.vec.Vec ((Array Std.U8 48#usize) × bytes.bytes.Bytes)) ×
    Std.Usize × Bool)
  := do
  loop
    (fun (iter1, parts2, at1, valid1) => posts.unbundle_loop.body bundle signed
      readers most iter1 parts2 at1 valid1)
    (iter, parts1, «at», valid)

/-- [chain_prepared::posts::unbundle]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.unbundle
  (bundle : bytes.bytes.Bytes) (signed : Slice Std.U8) (readers : Std.U128)
  (most : Std.Usize) :
  Result (Option (alloc.vec.Vec ((Array Std.U8 48#usize) × bytes.bytes.Bytes)))
  := do
  let i ← lift (UScalar.cast .U16 varve.setup.MAX_PARTIES)
  let i1 ← i + 1#u16
  let (parts1, «at», valid) ←
    posts.unbundle_loop { start := 1#u16, «end» := i1 } bundle signed readers
      most (alloc.vec.Vec.new ((Array Std.U8 48#usize) × bytes.bytes.Bytes))
      0#usize true
  if valid
  then
    let i2 ← bytes.bytes.Bytes.len bundle
    if «at» = i2
    then ok (some parts1)
    else ok none
  else ok none

/-- [chain_prepared::posts::body]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.body (signed : Slice Std.U8) : Result (Option (Slice Std.U8)) := do
  let o ← posts.end signed 0#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val < 6#usize
    then ok none
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) signed
          { start := 6#usize, «end» := val }
      ok (some s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Slice Std.U8) residual

/-- [chain_prepared::posts::LEAF]
    Source: 'prepared/src/posts.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.posts.LEAF : Result Std.Usize := do
  let i ← core.num.Usize.div_ceil varve.setup.TAIL 2#usize
  let i1 ← i * 3#usize
  varve.wire.CAPSULE + i1

/-- [chain_prepared::posts::max_keys]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.max_keys (setup : varve.setup.Setup) : Result Std.Usize := do
  let i ← posts.LEAF
  let i1 ← 2#usize + i
  let i2 ← 16#usize * varve.wire.DIGEST
  let i3 ← i1 + i2
  setup.plan.count * i3

/-- [chain_prepared::posts::encode_key]: loop body 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.posts.encode_key_loop.body
  (path : Slice (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize path i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [chain_prepared::posts::encode_key]: loop 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop]
def _root_.chain_prepared.posts.encode_key_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (path : Slice (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => posts.encode_key_loop.body path iter1 out1)
    (iter, out)

/-- [chain_prepared::posts::encode_key]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.encode_key
  (out : alloc.vec.Vec Std.U8) (key : Option varve_keys.key.Key)
  (path : Slice (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b := core.option.Option.is_some key
  let i ← lift (core.convert.num.FromU8Bool.from b)
  let out1 ← alloc.vec.Vec.push out i
  let i1 := Slice.len path
  let i2 ← lift (UScalar.cast .U8 i1)
  let out2 ← alloc.vec.Vec.push out1 i2
  let v ← varve_keys.key.leaf key
  let s := alloc.vec.Vec.deref v
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
  let i3 := Slice.len path
  posts.encode_key_loop { start := 0#usize, «end» := i3 } out3 path

/-- [chain_prepared::posts::encode_keys]: loop body 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.posts.encode_keys_loop.body
  (a : Array Std.U8 48#usize) (a1 : Array Std.U8 48#usize)
  (v : alloc.vec.Vec (Option varve_keys.key.Key))
  (v1 : alloc.vec.Vec (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some rank =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        varve_keys.key.Key)) v rank
    let v2 ←
      varve_keys.key.Keys.path { sid := a, run := a1, keys := v, tree := v1 }
        rank
    let s := alloc.vec.Vec.deref v2
    let out1 ← posts.encode_key out o1 s
    ok (cont (iter1, out1))

/-- [chain_prepared::posts::encode_keys]: loop 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop]
def _root_.chain_prepared.posts.encode_keys_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (a1 : Array Std.U8 48#usize) (v : alloc.vec.Vec (Option varve_keys.key.Key))
  (v1 : alloc.vec.Vec (Array Std.U8 48#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => posts.encode_keys_loop.body a a1 v v1 iter1 out1)
    (iter, out)

/-- [chain_prepared::posts::encode_keys]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.encode_keys
  (keys : varve_keys.key.Keys) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len keys.keys
  posts.encode_keys_loop { start := 0#usize, «end» := i } keys.sid keys.run
    keys.keys keys.tree (alloc.vec.Vec.new Std.U8)

/-- [chain_prepared::posts::decode_key]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.decode_key
  (setup : varve.setup.Setup) (root : Array Std.U8 48#usize)
  (run : Array Std.U8 48#usize) (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (rank : Std.Usize) :
  Result (Option ((Option varve_keys.key.Key) × Std.Usize))
  := do
  let i := Slice.len bytes1
  let i1 ← i - «at»
  if i1 < 2#usize
  then ok none
  else
    let i2 ← Slice.index_usize bytes1 «at»
    if i2 > 1#u8
    then ok none
    else
      let i3 ← Slice.index_usize bytes1 «at»
      let leaf ←
        if i3 = 1#u8
        then
          do
          let i4 ← varve.field.packed_len varve.setup.TAIL
          varve.wire.CAPSULE + i4
        else ok 0#usize
      let i4 ← «at» + 1#usize
      let i5 ← Slice.index_usize bytes1 i4
      let i6 ← lift (core.convert.num.FromUsizeU8.from i5)
      let path ← varve.wire.DIGEST * i6
      let i7 := Slice.len bytes1
      let i8 ← i7 - «at»
      let i9 ← i8 - 2#usize
      let i10 ← leaf + path
      if i9 < i10
      then ok none
      else
        let i11 ← «at» + 2#usize
        let «from» ← i11 + leaf
        let i12 ← varve.setup.Plan.keyed setup.plan rank
        let view ← lift (UScalar.cast .U64 i12)
        let i13 ← «at» + 2#usize
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
            { start := i13, «end» := «from» }
        let i14 ← «from» + path
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
            { start := «from», «end» := i14 }
        let (s2, _) ← core.slice.Slice.as_chunks 48#usize s1
        let o ← varve_keys.key.from_path setup root run view s s2
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i15 ← «from» + path
          ok (some (val, i15))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            ((Option varve_keys.key.Key) × Std.Usize) residual

/-- [chain_prepared::posts::decode_keys]: loop body 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.posts.decode_keys_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (b : Bool) (k : varve.setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (root : Array Std.U8 48#usize)
  (run : Array Std.U8 48#usize) (bytes1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Option varve_keys.key.Key)) («at» : Std.Usize)
  (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option varve_keys.key.Key)) × Std.Usize × Bool) ((alloc.vec.Vec (Option
    varve_keys.key.Key)) × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, «at», valid))
  | some rank =>
    if valid
    then
      let o1 ←
        posts.decode_key
          {
            sid := a,
            n := i,
            f := i1,
            t := i2,
            plan :=
              {
                views := i3,
                spare := i4,
                first := i5,
                every := i6,
                count := i7,
                timely := b
              },
            keys := k,
            encapsulation := v
          } root run bytes1 «at» rank
      match o1 with
      | none => ok (cont (iter1, keys, «at», false))
      | some p =>
        let (key, «to») := p
        let keys1 ← alloc.vec.Vec.push keys key
        ok (cont (iter1, keys1, «to», true))
    else ok (cont (iter1, keys, «at», false))

/-- [chain_prepared::posts::decode_keys]: loop 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop]
def _root_.chain_prepared.posts.decode_keys_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (b : Bool) (k : varve.setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (root : Array Std.U8 48#usize)
  (run : Array Std.U8 48#usize) (bytes1 : Slice Std.U8)
  (keys : alloc.vec.Vec (Option varve_keys.key.Key)) («at» : Std.Usize)
  (valid : Bool) :
  Result ((alloc.vec.Vec (Option varve_keys.key.Key)) × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, keys1, at1, valid1) => posts.decode_keys_loop.body a i i1 i2
      i3 i4 i5 i6 i7 b k v root run bytes1 iter1 keys1 at1 valid1)
    (iter, keys, «at», valid)

/-- [chain_prepared::posts::decode_keys]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.decode_keys
  (setup : varve.setup.Setup) (root : Array Std.U8 48#usize)
  (run : Array Std.U8 48#usize) (bytes1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (Option varve_keys.key.Key)))
  := do
  let (keys, «at», valid) ←
    posts.decode_keys_loop { start := 0#usize, «end» := setup.plan.count }
      setup.sid setup.n setup.f setup.t setup.plan.views setup.plan.spare
      setup.plan.first setup.plan.every setup.plan.count setup.plan.timely
      setup.keys setup.encapsulation root run bytes1 (alloc.vec.Vec.new (Option
      varve_keys.key.Key)) 0#usize true
  if valid
  then let i := Slice.len bytes1
       if «at» = i
       then ok (some keys)
       else ok none
  else ok none

/-- [chain_prepared::posts::store]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.store
  (joins : Slice Std.U8) (table : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len joins
  let i1 ← 4#usize + i
  let i2 := Slice.len table
  let i3 ← i1 + i2
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let out1 ← posts.push_sized out joins
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 table

/-- [chain_prepared::posts::unstore]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.unstore
  (bytes1 : Slice Std.U8) :
  Result (Option ((Slice Std.U8) × (Slice Std.U8)))
  := do
  let o ← posts.end bytes1 0#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes1 { start := 4#usize, «end» := val }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
        { start := val }
    ok (some (s, s1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Slice Std.U8) × (Slice Std.U8)) residual

/-- [chain_prepared::posts::cover]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.cover
  (setup : varve.setup.Setup) (table : varve.table.Table) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice varve.table.Row)
      table.rows 0#usize
  let v ← varve.table.Row.to_bytes r
  let s := alloc.vec.Vec.deref v
  let leaf ← varve.hash.leaf table.head.run 1#u32 s
  let i ← varve.setup.Plan.rows setup.plan
  let v1 ← varve.table.Table.path table 1#usize
  let s1 := alloc.vec.Vec.deref v1
  let o ← varve.tree.climb i 0#usize leaf s1
  let top ← core.option.Option.expect o (Rust.toStr "a table has rows")
  let out ← varve.table.Head.to_bytes table.head
  let s2 ← lift (Array.to_slice top)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2

end chain_prepared
