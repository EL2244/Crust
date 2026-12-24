-- Written by code/translate.sh from the crate graupel-reshare. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelReshare.Types
import Rust.GraupelReshare.Ext
import Rust.GraupelReshare.Funs.Arith
import Rust.GraupelReshare.Funs.CoreSrcSliceCmp
import Rust.GraupelReshare.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_reshare

variable [X : Ext]

/-- [graupel_reshare::BLINDS]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def BLINDS : Std.Usize := 40#usize

/-- [graupel_reshare::POINT]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible]
def POINT : Result Std.Usize := do
  let i ← graupel_fhe.opening.DEGREE
  i + BLINDS

/-- [graupel_reshare::WEIGHTS]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible]
def WEIGHTS : Result Std.Usize := do
  let i ← graupel_fhe.opening.DEGREE
  graupel.table.ZERO_ROWS * i

/-- [graupel_reshare::CAP]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def CAP : Result Std.U128 := 1#u128 <<< 85#i32

/-- [graupel_reshare::BLIND_DRAWS]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def BLIND_DRAWS : Std.Usize := 27#usize

/-- [graupel_reshare::BLIND_LAST]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible]
def BLIND_LAST : Result Std.I128 := 542#i128 <<< 61#i32

/-- [graupel_reshare::NONCE]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def NONCE : Std.Usize := 64#usize

/-- [graupel_reshare::TAG]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def TAG : Std.Usize := 32#usize

/-- [graupel_reshare::FRESH]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def FRESH : Std.Usize := 64#usize

/-- [graupel_reshare::KEM_KEY]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def KEM_KEY : Std.Usize := 1568#usize

/-- [graupel_reshare::CAPSULE]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def CAPSULE : Std.Usize := 1568#usize

/-- [graupel_reshare::NEW]
    Source: 'graupel/reshare/src/lib.rs' -/
@[global_simps, irreducible] def NEW : Std.Usize := 128#usize

/-- [graupel_reshare::{impl core::clone::Clone for graupel_reshare::Committee}::clone]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Committee.Insts.CoreCloneClone.clone
  (self : Committee) : Result Committee := do
  let i ← lift (core.clone.impls.CloneU8.clone self.threshold)
  let i1 ← lift (core.clone.impls.CloneU64.clone self.order)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.keys
  ok { threshold := i, order := i1, keys := v }

/-- [graupel_reshare::{graupel_reshare::Committee}::hash]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Committee.hash (self : Committee) : Result (Array Std.U8 64#usize) := do
  let s := alloc.vec.Vec.deref self.keys
  hash.committee self.threshold self.order s

/-- [graupel_reshare::{graupel_reshare::Committee}::valid]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Committee.valid_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done valid)
  | some k =>
    if valid
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v k
      let i := alloc.vec.Vec.len v1
      if i = KEM_KEY
      then
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v k
        let s := alloc.vec.Vec.deref v2
        let valid1 ← ext.valid_key s
        ok (cont (iter1, valid1))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [graupel_reshare::{graupel_reshare::Committee}::valid]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Committee.valid_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (valid : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, valid1) => Committee.valid_loop.body v iter1 valid1)
    (iter, valid)

/-- [graupel_reshare::{graupel_reshare::Committee}::valid]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Committee.valid (self : Committee) : Result Bool := do
  let t ← lift (UScalar.cast .Usize self.threshold)
  let n := alloc.vec.Vec.len self.keys
  let valid : Bool ←
    if 2#usize <= t
    then if t <= n
         then ok (n <= graupel.MAX_PARTIES)
         else ok false
    else ok false
  Committee.valid_loop { start := 0#usize, «end» := n } self.keys valid

/-- [graupel_reshare::kem_public_key]:
    Source: 'graupel/reshare/src/lib.rs' -/
def kem_public_key
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  let key ← ext.public_key seed
  let s := alloc.vec.Vec.deref key
  ct.open_slice core.marker.CopyU8 s
  ok key

/-- [graupel_reshare::rising]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.rising_loop.body
  (numbers : Slice Std.U8) (most : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rises : Bool) (floor : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rises)
  | some k =>
    let (iter2, rises1) ←
      if rises
      then
        do
        let i ← Slice.index_usize numbers k
        let i1 ← lift (UScalar.cast .Usize i)
        let b : Bool ←
          if floor <= i1
          then
            do
            let i2 ← Slice.index_usize numbers k
            let i3 ← lift (UScalar.cast .Usize i2)
            ok (i3 <= most)
          else ok false
        ok (iter1, b)
      else ok (iter1, false)
    let i ← Slice.index_usize numbers k
    let i1 ← lift (UScalar.cast .Usize i)
    let floor1 ← i1 + 1#usize
    ok (cont (iter2, rises1, floor1))

/-- [graupel_reshare::rising]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def rising_loop
  (iter : core.ops.range.Range Std.Usize) (numbers : Slice Std.U8)
  (most : Std.Usize) (rises : Bool) (floor : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, rises1, floor1) => rising_loop.body numbers most iter1 rises1
      floor1)
    (iter, rises, floor)

/-- [graupel_reshare::rising]:
    Source: 'graupel/reshare/src/lib.rs' -/
def rising (numbers : Slice Std.U8) (most : Std.Usize) : Result Bool := do
  let i := Slice.len numbers
  rising_loop { start := 0#usize, «end» := i } numbers most true 1#usize

/-- [graupel_reshare::listed]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.listed_loop.body
  (key : Slice Std.U8) (keys : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    if found
    then ok (cont (iter1, true))
    else
      let v ← Slice.index_usize keys k
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v ()
      let found1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s key
      ok (cont (iter1, found1))

/-- [graupel_reshare::listed]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def listed_loop
  (iter : core.ops.range.Range Std.Usize) (key : Slice Std.U8)
  (keys : Slice (alloc.vec.Vec Std.U8)) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => listed_loop.body key keys iter1 found1)
    (iter, found)

/-- [graupel_reshare::listed]:
    Source: 'graupel/reshare/src/lib.rs' -/
@[reducible]
def listed
  (key : Slice Std.U8) (keys : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) :
  Result Bool
  := do
  listed_loop { start := 0#usize, «end» := count } key keys false

/-- [graupel_reshare::keys_apart]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.keys_apart_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some k =>
    if apart
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v k
      let s := alloc.vec.Vec.deref v1
      let s1 := alloc.vec.Vec.deref v
      let b ← listed s s1 k
      ok (cont (iter1, ¬ b))
    else ok (cont (iter1, false))

/-- [graupel_reshare::keys_apart]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def keys_apart_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (apart : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => keys_apart_loop0.body v iter1 apart1)
    (iter, apart)

/-- [graupel_reshare::keys_apart]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.keys_apart_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some k =>
    if apart
    then
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 k
      let s := alloc.vec.Vec.deref v2
      let s1 := alloc.vec.Vec.deref v1
      let b ← listed s s1 k
      if b
      then ok (cont (iter1, false))
      else
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v1 k
        let s2 := alloc.vec.Vec.deref v3
        let s3 := alloc.vec.Vec.deref v
        let i := alloc.vec.Vec.len v
        let b1 ← listed s2 s3 i
        ok (cont (iter1, ¬ b1))
    else ok (cont (iter1, false))

/-- [graupel_reshare::keys_apart]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def keys_apart_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (apart : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => keys_apart_loop1.body v v1 iter1 apart1)
    (iter, apart)

/-- [graupel_reshare::keys_apart]:
    Source: 'graupel/reshare/src/lib.rs' -/
def keys_apart (old : Committee) (new : Committee) : Result Bool := do
  let i := alloc.vec.Vec.len old.keys
  let apart ← keys_apart_loop0 { start := 0#usize, «end» := i } old.keys true
  let i1 := alloc.vec.Vec.len new.keys
  keys_apart_loop1 { start := 0#usize, «end» := i1 } old.keys new.keys apart

/-- [graupel_reshare::place_taken]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.place_taken_loop.body
  (standing : Slice (Array Std.U8 129#usize))
  (committee : Array Std.U8 64#usize) (party : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (taken : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done taken)
  | some k =>
    if taken
    then ok (cont (iter1, true))
    else
      let a ← Slice.index_usize standing k
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
          { start := 64#usize, «end» := 128#usize }
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) committee ()
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
      if b
      then
        let a1 ← Slice.index_usize standing k
        let i ← Array.index_usize a1 128#usize
        ok (cont (iter1, i = party))
      else ok (cont (iter1, false))

/-- [graupel_reshare::place_taken]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def place_taken_loop
  (iter : core.ops.range.Range Std.Usize)
  (standing : Slice (Array Std.U8 129#usize))
  (committee : Array Std.U8 64#usize) (party : Std.U8) (taken : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, taken1) => place_taken_loop.body standing committee party
      iter1 taken1)
    (iter, taken)

/-- [graupel_reshare::place_taken]:
    Source: 'graupel/reshare/src/lib.rs' -/
def place_taken
  (standing : Slice (Array Std.U8 129#usize))
  (committee : Array Std.U8 64#usize) (party : Std.U8) :
  Result Bool
  := do
  let i := Slice.len standing
  place_taken_loop { start := 0#usize, «end» := i } standing committee party
    false

/-- [graupel_reshare::request]:
    Source: 'graupel/reshare/src/lib.rs' -/
def request
  (group : graupel.key.GroupKey) (old : Committee) (new : Committee)
  (signers : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← graupel.key.GroupKey.id group
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a1 ← Committee.hash old
  let s1 ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let a2 ← Committee.hash new
  let s2 ← lift (Array.to_slice a2)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 signers

/-- [graupel_reshare::{graupel_reshare::Task}::decode]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Task.decode
  (group : graupel.key.GroupKey) (old : Committee) (new : Committee)
  (bytes : Slice Std.U8) :
  Result (core.result.Result Task graupel.Abort)
  := do
  let i := Slice.len bytes
  let i1 ← lift (UScalar.cast .Usize group.threshold)
  let i2 ← 192#usize + i1
  if i < i2
  then ok (core.result.Result.Err graupel.Abort.BadTask)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 64#usize }
    let a ← graupel.key.GroupKey.id group
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then ok (core.result.Result.Err graupel.Abort.BadTask)
    else
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 64#usize, «end» := 128#usize }
      let a1 ← Committee.hash old
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let b1 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s2 s3
      if b1
      then ok (core.result.Result.Err graupel.Abort.BadTask)
      else
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := 128#usize, «end» := 192#usize }
        let a2 ← Committee.hash new
        let s5 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
        let b2 ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s4 s5
        if b2
        then ok (core.result.Result.Err graupel.Abort.BadTask)
        else
          let b3 ← Committee.valid old
          if b3
          then
            let b4 ← Committee.valid new
            if b4
            then
              let signers ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
                  { start := 192#usize }
              if old.threshold != group.threshold
              then ok (core.result.Result.Err graupel.Abort.BadTask)
              else
                let i3 := alloc.vec.Vec.len old.keys
                let i4 ← lift (UScalar.cast .Usize group.parties)
                if i3 != i4
                then ok (core.result.Result.Err graupel.Abort.BadTask)
                else
                  let i5 ← lift (UScalar.cast .Usize group.parties)
                  let b5 ← rising signers i5
                  if b5
                  then
                    if new.order <= old.order
                    then ok (core.result.Result.Err graupel.Abort.BadTask)
                    else
                      let b6 ← keys_apart old new
                      if b6
                      then
                        let id ← hash.reshare_task bytes
                        let c ← Committee.Insts.CoreCloneClone.clone old
                        let c1 ← Committee.Insts.CoreCloneClone.clone new
                        let v ←
                          alloc.slice.Slice.to_vec core.clone.CloneU8 signers
                        ok (core.result.Result.Ok
                          { id, old := c, new := c1, signers := v })
                      else ok (core.result.Result.Err graupel.Abort.BadTask)
                  else ok (core.result.Result.Err graupel.Abort.BadTask)
            else ok (core.result.Result.Err graupel.Abort.BadTask)
          else ok (core.result.Result.Err graupel.Abort.BadTask)

/-- [graupel_reshare::{graupel_reshare::Task}::numbers]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Task.numbers_loop0.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v k
    let i1 ← lift (UScalar.cast .Usize i)
    let numbers1 ← alloc.vec.Vec.push numbers i1
    ok (cont (iter1, numbers1))

/-- [graupel_reshare::{graupel_reshare::Task}::numbers]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Task.numbers_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (numbers : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, numbers1) => Task.numbers_loop0.body v iter1 numbers1)
    (iter, numbers)

/-- [graupel_reshare::{graupel_reshare::Task}::numbers]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Task.numbers_loop1.body
  (iter : core.ops.range.Range Std.Usize) (numbers : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some i =>
    let i1 ← NEW + i
    let i2 ← i1 + 1#usize
    let numbers1 ← alloc.vec.Vec.push numbers i2
    ok (cont (iter1, numbers1))

/-- [graupel_reshare::{graupel_reshare::Task}::numbers]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Task.numbers_loop1
  (iter : core.ops.range.Range Std.Usize) (numbers : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, numbers1) => Task.numbers_loop1.body iter1 numbers1)
    (iter, numbers)

/-- [graupel_reshare::{graupel_reshare::Task}::numbers]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Task.numbers (self : Task) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.signers
  let i1 := alloc.vec.Vec.len self.new.keys
  let i2 ← i + i1
  let numbers := alloc.vec.Vec.with_capacity Std.Usize i2
  let i3 := alloc.vec.Vec.len self.signers
  let numbers1 ←
    Task.numbers_loop0 { start := 0#usize, «end» := i3 } self.signers numbers
  let i4 := alloc.vec.Vec.len self.new.keys
  Task.numbers_loop1 { start := 0#usize, «end» := i4 } numbers1

/-- [graupel_reshare::{graupel_reshare::Task}::kem_key]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Task.kem_key
  (self : Task) (place : Std.Usize) : Result (Slice Std.U8) := do
  let old := alloc.vec.Vec.len self.signers
  if place < old
  then
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.signers place
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.old.keys i2
    ok (alloc.vec.Vec.deref v)
  else
    let i ← place - old
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.new.keys i
    ok (alloc.vec.Vec.deref v)

/-- [graupel_reshare::{graupel_reshare::Task}::keyed]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Task.keyed_loop.body
  (place : Std.Usize) (old : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some other =>
    if other != place
    then
      if place >= old
      then let out1 ← alloc.vec.Vec.push out other
           ok (cont (iter1, out1))
      else
        if other >= old
        then let out1 ← alloc.vec.Vec.push out other
             ok (cont (iter1, out1))
        else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [graupel_reshare::{graupel_reshare::Task}::keyed]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Task.keyed_loop
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize) (old : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => Task.keyed_loop.body place old iter1 out1)
    (iter, out)

/-- [graupel_reshare::{graupel_reshare::Task}::keyed]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Task.keyed
  (self : Task) (place : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let old := alloc.vec.Vec.len self.signers
  let i := alloc.vec.Vec.len self.signers
  let i1 := alloc.vec.Vec.len self.new.keys
  let all ← i + i1
  Task.keyed_loop { start := 0#usize, «end» := all } place old
    (alloc.vec.Vec.new Std.Usize)

/-- [graupel_reshare::kem_pair_key]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.kem_pair_key_loop.body
  (first : zeroize.Zeroizing (Array Std.U8 32#usize))
  (second : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (key : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some k =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) first
    let i ← Array.index_usize a k
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) second
    let i1 ← Array.index_usize a1 k
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key
    let i2 ← lift (i ^^^ i1)
    let a3 ← Array.update a2 k i2
    let z := deref_mut_back a3
    ok (cont (iter1, z))

/-- [graupel_reshare::kem_pair_key]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def kem_pair_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (first : zeroize.Zeroizing (Array Std.U8 32#usize))
  (second : zeroize.Zeroizing (Array Std.U8 32#usize))
  (key : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, key1) => kem_pair_key_loop.body first second iter1 key1)
    (iter, key)

/-- [graupel_reshare::kem_pair_key]:
    Source: 'graupel/reshare/src/lib.rs' -/
def kem_pair_key
  (a : Std.Usize) (b : Std.Usize) (task : Array Std.U8 64#usize)
  (from_a : Slice Std.U8) (from_b : Slice Std.U8) (secret_ab : Slice Std.U8)
  (secret_ba : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let (low, high) ← if a < b
                    then ok (from_a, from_b)
                    else ok (from_b, from_a)
  let a1 ← hash.pair_key_part secret_ab a b task low high
  let first ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ← hash.pair_key_part secret_ba b a task low high
  let second ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
  let a3 := Array.repeat 32#usize 0#u8
  let key ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a3
  kem_pair_key_loop { start := 0#usize, «end» := graupel.pads.PAIR_KEY } first
    second key

/-- [graupel_reshare::{graupel_reshare::Run}::coins]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.coins
  (self : Run) (purpose : Slice Std.U8) (n : Std.Usize)
  (view : Array Std.U8 64#usize) (length : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.lasting
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v ()
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.numbers self.place
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      48#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.fresh
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  hash.reshare_draw s i s1 purpose n view length

/-- [graupel_reshare::{graupel_reshare::Run}::sent_coins]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.sent_coins
  (self : Run) (purpose : Slice Std.U8) (view : Array Std.U8 64#usize)
  (length : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let coins ← Run.coins self purpose 0#usize view length
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let s := alloc.vec.Vec.deref v
  ct.open_slice core.marker.CopyU8 s
  ok coins

/-- [graupel_reshare::{graupel_reshare::Run}::key]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.key (self : Run) (other : Std.Usize) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
  let i ← graupel.pads.PAIR_KEY * other
  let i1 ← other + 1#usize
  let i2 ← graupel.pads.PAIR_KEY * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i, «end» := i2 }

/-- [graupel_reshare::{graupel_reshare::Run}::pair]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.pair
  (self : Run) (other : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.numbers self.place
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.numbers other
  if a < b
  then ok (a, b)
  else ok (b, a)

/-- [graupel_reshare::{graupel_reshare::Run}::tag_between]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.tag_between
  (self : Run) (other : Std.Usize) («name» : Slice Std.U8)
  (view : Array Std.U8 64#usize) («from» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let (low, high) ← Run.pair self other
  let s ← Run.key self other
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.numbers «from»
  hash.echo s self.id low high «name» i view

/-- [graupel_reshare::{graupel_reshare::Run}::tag]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.tag
  (self : Run) (other : Std.Usize) («name» : Slice Std.U8)
  (view : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  Run.tag_between self other «name» view self.place

/-- [graupel_reshare::{graupel_reshare::Run}::tag_from]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.tag_from
  (self : Run) (other : Std.Usize) («name» : Slice Std.U8)
  (view : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  Run.tag_between self other «name» view other

/-- [graupel_reshare::{graupel_reshare::Run}::point_stream]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Run.point_stream_loop0_loop0.body
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) values
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 k
    let i1 ← lift (UScalar.cast .U32 i)
    let v2 ← alloc.vec.Vec.push v i1
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [graupel_reshare::{graupel_reshare::Run}::point_stream]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Run.point_stream_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => Run.point_stream_loop0_loop0.body values iter1 out1)
    (iter, out)

/-- [graupel_reshare::{graupel_reshare::Run}::point_stream]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Run.point_stream_loop0.body
  (self : Run) (other : Std.Usize) («name» : Slice Std.U8) (low : Std.Usize)
  (high : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Run.key self other
    let i1 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let i2 ← POINT
    let values ← hash.reshare_point s self.id low high «name» i i2 i1
    let i3 ← POINT
    let out1 ←
      Run.point_stream_loop0_loop0 { start := 0#usize, «end» := i3 } out values
    ok (cont (iter1, out1))

/-- [graupel_reshare::{graupel_reshare::Run}::point_stream]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Run.point_stream_loop0
  (iter : core.ops.range.Range Std.Usize) (self : Run) (other : Std.Usize)
  («name» : Slice Std.U8) (low : Std.Usize) (high : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => Run.point_stream_loop0.body self other «name» low
      high iter1 out1)
    (iter, out)

/-- [graupel_reshare::{graupel_reshare::Run}::point_stream]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.point_stream
  (self : Run) (other : Std.Usize) («name» : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let (low, high) ← Run.pair self other
  let i ← POINT
  let i1 ← graupel_fhe.opening.LIMBS * i
  let v := alloc.vec.Vec.with_capacity Std.U32 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  Run.point_stream_loop0
    { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } self other «name»
    low high out

/-- [graupel_reshare::{graupel_reshare::Run}::add_padded]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.add_padded
  (self : Run) (ring : graupel_fhe.opening.Ring) (point : Slice Std.U32)
  (j : Std.Usize) (bytes : Slice Std.U8) :
  Result (Bool × (Slice Std.U32))
  := do
  let i ← POINT
  let r ← graupel.sharing.read bytes i
  match r with
  | core.result.Result.Ok value =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) value
    let s := alloc.vec.Vec.deref v
    let point1 ← graupel_fhe.opening.Ring.add ring point s
    let s1 ←
      lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
    let z ← Run.point_stream self j s1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v1
    let point2 ← graupel_fhe.opening.Ring.subtract ring point1 s2
    ok (true, point2)
  | core.result.Result.Err _ => ok (false, point)

/-- [graupel_reshare::{graupel_reshare::Run}::greet]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Run.greet_loop.body
  (a : Array Std.U8 64#usize) (c : Committee) (c1 : Committee)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (keyed : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (capsules : alloc.vec.Vec Std.U8)
  (secrets : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec
    Std.U8) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (capsules, secrets))
  | some k =>
    let a2 := Array.repeat 32#usize 0#u8
    let randomness ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
    let (a3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) randomness
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
    let s1 ←
      lift (Array.to_slice
        (Array.make 7#usize [
          99#u8, 97#u8, 112#u8, 115#u8, 117#u8, 108#u8, 101#u8
          ]))
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keyed k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i1
    let z3 ←
      Run.coins
        {
          task := { id := a, old := c, new := c1, signers := v },
          place := i,
          numbers := v1,
          lasting := z,
          fresh := z1,
          keys := z2,
          id := a1
        } s1 i2 a 32#usize
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z3
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keyed k
    let s4 ← Task.kem_key { id := a, old := c, new := c1, signers := v } i3
    let a4 := to_slice_mut_back s3
    let randomness1 := deref_mut_back a4
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) randomness1
    let o1 ← ext.encapsulate s4 a5
    let (capsule, secret) ←
      core.option.Option.expect o1 (Rust.toStr "keys that passed the checks")
    let s5 := alloc.vec.Vec.deref capsule
    let capsules1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 capsules s5
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) secrets
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) secret
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s6
    let secrets1 := deref_mut_back1 v4
    ok (cont (iter1, capsules1, secrets1))

/-- [graupel_reshare::{graupel_reshare::Run}::greet]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Run.greet_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (c1 : Committee) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (keyed : alloc.vec.Vec Std.Usize) (capsules : alloc.vec.Vec Std.U8)
  (secrets : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, capsules1, secrets1) => Run.greet_loop.body a c c1 v i v1 z z1
      z2 a1 keyed iter1 capsules1 secrets1)
    (iter, capsules, secrets)

/-- [graupel_reshare::{graupel_reshare::Run}::greet]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.greet
  (self : Run) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let z ← Run.coins self s 0#usize self.task.id NONCE
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let keyed ← Task.keyed self.task self.place
  let i := alloc.vec.Vec.len keyed
  let i1 ← 32#usize * i
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
  let secrets ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i2 := alloc.vec.Vec.len keyed
  let (capsules, secrets1) ←
    Run.greet_loop { start := 0#usize, «end» := i2 } self.task.id self.task.old
      self.task.new self.task.signers self.place self.numbers self.lasting
      self.fresh self.keys self.id keyed (alloc.vec.Vec.new Std.U8) secrets
  let s2 := alloc.vec.Vec.deref capsules
  let message1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message s2
  ok (message1, capsules, secrets1)

/-- [graupel_reshare::{graupel_reshare::Run}::link]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.link
  (self : Run) (host : Array Std.U8 64#usize) (other : Std.Usize)
  («to» : Slice Std.U8) («from» : Slice Std.U8) (secret : Slice Std.U8) :
  Result (Bool × Run)
  := do
  let o ← ext.decapsulate host «from»
  match o with
  | none => ok (false, self)
  | some theirs =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.numbers self.place
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.numbers other
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) theirs
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let key ← kem_pair_key a b self.task.id «to» «from» secret s
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
    let i ← graupel.pads.PAIR_KEY * other
    let i1 ← other + 1#usize
    let i2 ← graupel.pads.PAIR_KEY * i1
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i, «end» := i2 }
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let v1 := index_mut_back s3
    let z := deref_mut_back v1
    ok (true, { self with keys := z })

/-- [graupel_reshare::{graupel_reshare::Run}::keying]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Run.keying_loop.body
  (host : Array Std.U8 64#usize) (sent : Slice Std.U8) (secrets : Slice Std.U8)
  (keyed : alloc.vec.Vec Std.Usize) (capsules : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : Run) (opened : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Run × Bool) (Run ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, opened))
  | some k =>
    let «to» ← graupel.wire.piece sent CAPSULE k
    let «from» ← graupel.wire.piece capsules CAPSULE k
    if opened
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          keyed k
      let s ← graupel.wire.piece secrets 32#usize k
      let (opened1, self1) ← Run.link self host i «to» «from» s
      ok (cont (iter1, self1, opened1))
    else ok (cont (iter1, self, false))

/-- [graupel_reshare::{graupel_reshare::Run}::keying]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Run.keying_loop
  (iter : core.ops.range.Range Std.Usize) (self : Run)
  (host : Array Std.U8 64#usize) (sent : Slice Std.U8) (secrets : Slice Std.U8)
  (keyed : alloc.vec.Vec Std.Usize) (capsules : Slice Std.U8) (opened : Bool) :
  Result (Run × Bool)
  := do
  loop
    (fun (iter1, self1, opened1) => Run.keying_loop.body host sent secrets
      keyed capsules iter1 self1 opened1)
    (iter, self, opened)

/-- [graupel_reshare::{graupel_reshare::Run}::keying]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.keying
  (self : Run) (host : Array Std.U8 64#usize) (reply : Slice Std.U8)
  (sent : Slice Std.U8) (secrets : Slice Std.U8) :
  Result ((core.result.Result Unit graupel.Abort) × Run)
  := do
  let all := alloc.vec.Vec.len self.numbers
  let keyed ← Task.keyed self.task self.place
  let i := Slice.len reply
  let i1 ← NONCE * all
  let i2 := alloc.vec.Vec.len keyed
  let i3 ← CAPSULE * i2
  let i4 ← i1 + i3
  if i != i4
  then ok (core.result.Result.Err graupel.Abort.Malformed, self)
  else
    let i5 ← NONCE * all
    let nonces ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := i5 }
    let s ← graupel.wire.piece nonces NONCE self.place
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
    let z ← Run.sent_coins self s1 self.task.id NONCE
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s2
    if b
    then ok (core.result.Result.Err graupel.Abort.OwnEntryChanged, self)
    else
      let s3 := alloc.vec.Vec.deref self.task.signers
      let a ← hash.reshare_id self.task.id s3 nonces
      let i6 ← NONCE * all
      let capsules ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := i6 }
      let i7 := alloc.vec.Vec.len keyed
      let (self1, opened) ←
        Run.keying_loop { start := 0#usize, «end» := i7 } { self with id := a }
          host sent secrets keyed capsules true
      if opened
      then ok (core.result.Result.Ok (), self1)
      else ok (core.result.Result.Err graupel.Abort.Malformed, self1)

/-- [graupel_reshare::{graupel_reshare::Run}::joined_tags]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Run.joined_tags_loop.body
  (a : Array Std.U8 64#usize) (c : Committee) (c1 : Committee)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some other =>
    if other != i
    then
      let s ←
        lift (Array.to_slice
          (Array.make 6#usize [
            106#u8, 111#u8, 105#u8, 110#u8, 101#u8, 100#u8
            ]))
      let a2 ←
        Run.tag
          {
            task := { id := a, old := c, new := c1, signers := v },
            place := i,
            numbers := v1,
            lasting := z,
            fresh := z1,
            keys := z2,
            id := a1
          } other s a1
      let s1 ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [graupel_reshare::{graupel_reshare::Run}::joined_tags]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Run.joined_tags_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (c1 : Committee) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => Run.joined_tags_loop.body a c c1 v i v1 z z1 z2 a1
      iter1 out1)
    (iter, out)

/-- [graupel_reshare::{graupel_reshare::Run}::joined_tags]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.joined_tags (self : Run) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.task.signers
  Run.joined_tags_loop { start := 0#usize, «end» := i } self.task.id
    self.task.old self.task.new self.task.signers self.place self.numbers
    self.lasting self.fresh self.keys self.id (alloc.vec.Vec.new Std.U8)

/-- [graupel_reshare::{graupel_reshare::Run}::dealt_tags]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Run.dealt_tags_loop.body
  (a : Array Std.U8 64#usize) (c : Committee) (c1 : Committee)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some other =>
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
    let a2 ←
      Run.tag
        {
          task := { id := a, old := c, new := c1, signers := v },
          place := i,
          numbers := v1,
          lasting := z,
          fresh := z1,
          keys := z2,
          id := a1
        } other s a1
    let s1 ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [graupel_reshare::{graupel_reshare::Run}::dealt_tags]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Run.dealt_tags_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (c1 : Committee) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => Run.dealt_tags_loop.body a c c1 v i v1 z z1 z2 a1
      iter1 out1)
    (iter, out)

/-- [graupel_reshare::{graupel_reshare::Run}::dealt_tags]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Run.dealt_tags (self : Run) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.task.signers
  let i1 := alloc.vec.Vec.len self.numbers
  Run.dealt_tags_loop { start := i, «end» := i1 } self.task.id self.task.old
    self.task.new self.task.signers self.place self.numbers self.lasting
    self.fresh self.keys self.id (alloc.vec.Vec.new Std.U8)

/-- [graupel_reshare::new_run]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.new_run_loop.body
  (task : Task) (old_keys : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (Task × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (task, keys))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        task.signers k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let «at» ← graupel.pads.PAIR_KEY * i2
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) keys
    let i3 ← graupel.pads.PAIR_KEY * k
    let i4 ← k + 1#usize
    let i5 ← graupel.pads.PAIR_KEY * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i3, «end» := i5 }
    let i6 ← «at» + graupel.pads.PAIR_KEY
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) old_keys { start := «at», «end» := i6 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v1 := index_mut_back s2
    let keys1 := deref_mut_back v1
    ok (cont (iter1, keys1))

/-- [graupel_reshare::new_run]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def new_run_loop
  (iter : core.ops.range.Range Std.Usize) (task : Task)
  (old_keys : Slice Std.U8) (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (Task × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, keys1) => new_run_loop.body task old_keys iter1 keys1)
    (iter, keys)

/-- [graupel_reshare::new_run]:
    Source: 'graupel/reshare/src/lib.rs' -/
def new_run
  (task : Task) (place : Std.Usize) (lasting : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) (old_keys : Slice Std.U8) :
  Result Run
  := do
  let numbers ← Task.numbers task
  let i := alloc.vec.Vec.len numbers
  let i1 ← graupel.pads.PAIR_KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let b ← core.slice.Slice.is_empty old_keys
  let (task1, kept) ←
    if b
    then ok (task, 0#usize)
    else let kept1 := alloc.vec.Vec.len task.signers
         ok (task, kept1)
  let (task2, keys1) ←
    new_run_loop { start := 0#usize, «end» := kept } task1 old_keys keys
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 lasting
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s ← lift (Array.to_slice fresh)
  let z1 ← graupel.key.held 48#usize s
  let a := Array.repeat 64#usize 0#u8
  ok
    {
      task := task2,
      place,
      numbers,
      lasting := z,
      fresh := z1,
      keys := keys1,
      id := a
    }

/-- [graupel_reshare::start_old]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.start_old_loop.body
  (share : graupel.key.KeyShare) (task : Task) (place : Std.Usize) :
  Result (ControlFlow Std.Usize ((Array Std.U8 64#usize) × Committee ×
    Committee × (alloc.vec.Vec Std.U8) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len task.signers
  if place < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        task.signers place
    let i2 ← graupel.key.KeyShare.impl.party share
    if i1 != i2
    then let place1 ← place + 1#usize
         ok (cont place1)
    else ok (done (task.id, task.old, task.new, task.signers, place))
  else ok (done (task.id, task.old, task.new, task.signers, place))

/-- [graupel_reshare::start_old]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def start_old_loop
  (share : graupel.key.KeyShare) (task : Task) (place : Std.Usize) :
  Result ((Array Std.U8 64#usize) × Committee × Committee × (alloc.vec.Vec
    Std.U8) × Std.Usize)
  := do
  loop
    (fun place1 => start_old_loop.body share task place1)
    place

/-- [graupel_reshare::start_old]:
    Source: 'graupel/reshare/src/lib.rs' -/
def start_old
  (share : graupel.key.KeyShare) (host : Array Std.U8 64#usize)
  (old : Committee) (new : Committee) (task : Slice Std.U8)
  (seed : Array Std.U8 48#usize) :
  Result (core.result.Result (OldGreeted × (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let gk ← graupel.key.KeyShare.impl.group share
  let r ← Task.decode gk old new task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← Committee.hash old
    let a1 ← graupel.key.KeyShare.impl.committee share
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a1
    if b
    then ok (core.result.Result.Err graupel.Abort.BadTask)
    else
      let i ← graupel.key.KeyShare.impl.order share
      if old.order != i
      then ok (core.result.Result.Err graupel.Abort.BadTask)
      else
        let (a2, c, c1, v, place) ← start_old_loop share val 0#usize
        let i1 := alloc.vec.Vec.len v
        if place = i1
        then ok (core.result.Result.Err graupel.Abort.BadTask)
        else
          let v1 ← kem_public_key host
          let i2 ← graupel.key.KeyShare.impl.party share
          let i3 ← lift (UScalar.cast .Usize i2)
          let i4 ← i3 - 1#usize
          let v2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) old.keys i4
          let b1 ←
            alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v1 v2
          if b1
          then ok (core.result.Result.Err graupel.Abort.BadTask)
          else
            let a3 ← graupel.key.KeyShare.impl.coin_key share
            let s ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
            let s1 ← graupel.key.KeyShare.impl.pair_keys share
            let run ←
              new_run { id := a2, old := c, new := c1, signers := v } place s
                seed s1
            let (message, sent, secrets) ← Run.greet run
            let s2 ← lift (Array.to_slice host)
            let z ← graupel.key.held 64#usize s2
            let s3 ← graupel.key.KeyShare.impl.share share
            let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
            let z1 ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
            ok (core.result.Result.Ok
              ({ run, host := z, share := z1, sent, secrets }, message))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (OldGreeted × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      graupel.Abort) residual

/-- [graupel_reshare::{graupel_reshare::OldGreeted}::join]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.OldGreeted.join
  (self : OldGreeted) (reply : Slice Std.U8) :
  Result (core.result.Result (OldJoined × (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.host
  let s := alloc.vec.Vec.deref self.sent
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.secrets
  let s1 := alloc.vec.Vec.deref v
  let (r, r1) ← Run.keying self.run a reply s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let tags ← Run.joined_tags r1
    ok (core.result.Result.Ok ({ run := r1, share := self.share }, tags))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (OldJoined × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      graupel.Abort) residual

/-- [graupel_reshare::tags_hold]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.tags_hold_loop0_loop0.body
  (reply : Slice Std.U8) («at» : Std.Usize) (due : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (wrong : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some b =>
    let i ← Array.index_usize due b
    let i1 ← TAG * «at»
    let i2 ← i1 + b
    let i3 ← Slice.index_usize reply i2
    let i4 ← lift (i ^^^ i3)
    let wrong1 ← lift (wrong ||| i4)
    ok (cont (iter1, wrong1))

/-- [graupel_reshare::tags_hold]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def tags_hold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (wrong : Std.U8) («at» : Std.Usize) (due : Array Std.U8 32#usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1) => tags_hold_loop0_loop0.body reply «at» due iter1
      wrong1)
    (iter, wrong)

/-- [graupel_reshare::tags_hold]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.tags_hold_loop0.body
  (run : Run) (reply : Slice Std.U8) («name» : Slice Std.U8)
  (view : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (wrong : Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.Usize)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some other =>
    if other != run.place
    then
      let due ← Run.tag_from run other «name» view
      let wrong1 ←
        tags_hold_loop0_loop0 { start := 0#usize, «end» := TAG } reply wrong
          «at» due
      let at1 ← «at» + 1#usize
      ok (cont (iter1, wrong1, at1))
    else ok (cont (iter1, wrong, «at»))

/-- [graupel_reshare::tags_hold]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def tags_hold_loop0
  (iter : core.ops.range.Range Std.Usize) (run : Run) (reply : Slice Std.U8)
  («name» : Slice Std.U8) (view : Array Std.U8 64#usize) (wrong : Std.U8)
  («at» : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1, at1) => tags_hold_loop0.body run reply «name» view
      iter1 wrong1 at1)
    (iter, wrong, «at»)

/-- [graupel_reshare::tags_hold]:
    Source: 'graupel/reshare/src/lib.rs' -/
def tags_hold
  (run : Run) (reply : Slice Std.U8) («name» : Slice Std.U8)
  (view : Array Std.U8 64#usize) (senders : Std.Usize) :
  Result (core.result.Result Unit graupel.Abort)
  := do
  let i := Slice.len reply
  let i1 ← senders - 1#usize
  let i2 ← TAG * i1
  if i != i2
  then ok (core.result.Result.Err graupel.Abort.Malformed)
  else
    let wrong ←
      tags_hold_loop0 { start := 0#usize, «end» := senders } run reply «name»
        view 0#u8 0#usize
    let i3 ← core.hint.black_box wrong
    let b ← ct.open core.core.marker.CopyBool (i3 = 0#u8)
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err graupel.Abort.BadTag)

/-- [graupel_reshare::blinds]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.blinds_loop0_loop0.body
  (k : Std.Usize) (blind : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let i2 ← arith.residue blind i1
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i3 ← i * BLINDS
    let i4 ← i3 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i4
    let v1 := index_mut_back i2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel_reshare::blinds]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def blinds_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (blind : Std.I128) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => blinds_loop0_loop0.body k blind iter1 out1)
    (iter, out)

/-- [graupel_reshare::blinds]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.blinds_loop0.body
  (bytes : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let i ← 16#usize * BLIND_DRAWS
    let i1 ← i * k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i1 }
    let i2 ← BLIND_LAST
    let blind ← graupel.sampler.weighted s BLIND_DRAWS i2
    let out1 ←
      blinds_loop0_loop0
        { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } out k blind
    ok (cont (iter1, out1))

/-- [graupel_reshare::blinds]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def blinds_loop0
  (iter : core.ops.range.Range Std.Usize)
  (bytes : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => blinds_loop0.body bytes iter1 out1)
    (iter, out)

/-- [graupel_reshare::blinds]:
    Source: 'graupel/reshare/src/lib.rs' -/
def blinds
  (run : Run) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 98#u8, 108#u8, 105#u8, 110#u8, 100#u8, 115#u8 ]))
  let i ← 16#usize * BLIND_DRAWS
  let i1 ← i * BLINDS
  let bytes ← Run.coins run s 0#usize run.id i1
  let i2 ← graupel_fhe.opening.LIMBS * BLINDS
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  blinds_loop0 { start := 0#usize, «end» := BLINDS } bytes out

/-- [graupel_reshare::in_a_row]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.in_a_row_loop.body
  (first : Slice Std.U32) (second : Slice Std.U32) (m : Std.Usize)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← i * m
    let i2 ← i + 1#usize
    let i3 ← i2 * m
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) first { start := i1, «end» := i3 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s
    let out1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out1
    let i4 ← i * n
    let i5 ← i + 1#usize
    let i6 ← i5 * n
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) second { start := i4, «end» := i6 }
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v2 s1
    let out2 := deref_mut_back1 v3
    ok (cont (iter1, out2))

/-- [graupel_reshare::in_a_row]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def in_a_row_loop
  (iter : core.ops.range.Range Std.Usize) (first : Slice Std.U32)
  (second : Slice Std.U32) (m : Std.Usize) (n : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => in_a_row_loop.body first second m n iter1 out1)
    (iter, out)

/-- [graupel_reshare::in_a_row]:
    Source: 'graupel/reshare/src/lib.rs' -/
def in_a_row
  (first : Slice Std.U32) (second : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len first
  let m ← i / graupel_fhe.opening.LIMBS
  let i1 := Slice.len second
  let n ← i1 / graupel_fhe.opening.LIMBS
  let i2 ← m + n
  let i3 ← graupel_fhe.opening.LIMBS * i2
  let v := alloc.vec.Vec.with_capacity Std.U32 i3
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  in_a_row_loop { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } first
    second m n out

/-- [graupel_reshare::value_at]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.value_at_loop0.body
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k =>
    let i ← lift (UScalar.cast .U8 k)
    let points1 ← alloc.vec.Vec.push points i
    ok (cont (iter1, points1))

/-- [graupel_reshare::value_at]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def value_at_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, points1) => value_at_loop0.body iter1 points1)
    (iter, points)

/-- [graupel_reshare::value_at]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.value_at_loop1.body
  (x : Std.U8) (points : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 6#usize))) (alloc.vec.Vec (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let s := alloc.vec.Vec.deref points
    let i ← lift (UScalar.cast .U8 k)
    let a ← graupel.sharing.lagrange s x i
    let weights1 ← alloc.vec.Vec.push weights a
    ok (cont (iter1, weights1))

/-- [graupel_reshare::value_at]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def value_at_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Std.U8)
  (points : alloc.vec.Vec Std.U8)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, weights1) => value_at_loop1.body x points iter1 weights1)
    (iter, weights)

/-- [graupel_reshare::value_at]:
    Source: 'graupel/reshare/src/lib.rs' -/
def value_at
  (ring : graupel_fhe.opening.Ring)
  (values : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (x : Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len values
  let points := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len values
  let points1 ← value_at_loop0 { start := 0#usize, «end» := i1 } points
  let i2 := Slice.len values
  let weights := alloc.vec.Vec.with_capacity (Array Std.U64 6#usize) i2
  let i3 := Slice.len values
  let weights1 ←
    value_at_loop1 { start := 0#usize, «end» := i3 } x points1 weights
  let s := alloc.vec.Vec.deref weights1
  graupel_fhe.opening.Ring.combine ring values s

/-- [graupel_reshare::{graupel_reshare::OldJoined}::deal]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.OldJoined.deal_loop0.body
  (a : Array Std.U8 64#usize) (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (old : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i3 =>
    let i4 ← old + i3
    let i5 ← i4 - 1#usize
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 112#u8, 111#u8, 105#u8, 110#u8, 116#u8 ]))
    let z3 ←
      Run.point_stream
        {
          task :=
            {
              id := a,
              old := c,
              new := { threshold := i, order := i1, keys := v },
              signers := v1
            },
          place := i2,
          numbers := v2,
          lasting := z,
          fresh := z1,
          keys := z2,
          id := a1
        } i5 s
    let values1 ← alloc.vec.Vec.push values z3
    ok (cont (iter1, values1))

/-- [graupel_reshare::{graupel_reshare::OldJoined}::deal]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.OldJoined.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (old : Std.Usize)
  (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, values1) => OldJoined.deal_loop0.body a c i i1 v v1 i2 v2 z z1
      z2 a1 old iter1 values1)
    (iter, values)

/-- [graupel_reshare::{graupel_reshare::OldJoined}::deal]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.OldJoined.deal_loop1.body
  (a : Array Std.U8 64#usize) (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (ring : graupel_fhe.opening.Ring) (old : Std.Usize)
  (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize) (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some i3 =>
    let s := alloc.vec.Vec.deref values
    let i4 ← lift (UScalar.cast .U8 i3)
    let value ← value_at ring s i4
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) value
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let i5 ← old + i3
    let i6 ← i5 - 1#usize
    let s2 ←
      lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
    let z3 ←
      Run.point_stream
        {
          task :=
            {
              id := a,
              old := c,
              new := { threshold := i, order := i1, keys := v },
              signers := v1
            },
          place := i2,
          numbers := v2,
          lasting := z,
          fresh := z1,
          keys := z2,
          id := a1
        } i6 s2
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z3
    let s3 := alloc.vec.Vec.deref v4
    let s4 ← graupel_fhe.opening.Ring.add ring s1 s3
    let v5 := deref_mut_back1 s4
    let value1 := deref_mut_back v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) value1
    let s5 := alloc.vec.Vec.deref v6
    let z4 ← graupel.sharing.write s5
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z4
    let s6 := alloc.vec.Vec.deref v7
    let message1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message s6
    ok (cont (iter1, message1))

/-- [graupel_reshare::{graupel_reshare::OldJoined}::deal]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.OldJoined.deal_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (ring : graupel_fhe.opening.Ring) (old : Std.Usize)
  (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => OldJoined.deal_loop1.body a c i i1 v v1 i2 v2 z
      z1 z2 a1 ring old values iter1 message1)
    (iter, message)

/-- [graupel_reshare::{graupel_reshare::OldJoined}::deal]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.OldJoined.deal
  (self : OldJoined) (ring : graupel_fhe.opening.Ring) (reply : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) graupel.Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 106#u8, 111#u8, 105#u8, 110#u8, 101#u8, 100#u8 ]))
  let i := alloc.vec.Vec.len self.run.numbers
  let r ← tags_hold self.run reply s self.run.id i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let old := alloc.vec.Vec.len self.run.task.signers
    let t ← lift (UScalar.cast .Usize self.run.task.new.threshold)
    let n := alloc.vec.Vec.len self.run.task.new.keys
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.share
    let s1 := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    let weighted ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) weighted
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 := alloc.vec.Vec.deref self.run.task.signers
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.run.task.signers self.run.place
    let a ← graupel.sharing.lagrange s3 0#u8 i1
    let s4 ← graupel_fhe.opening.Ring.scale ring s2 a
    let v3 := deref_mut_back1 s4
    let weighted1 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) weighted1
    let s5 := alloc.vec.Vec.deref v4
    let z ← blinds self.run
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s6 := alloc.vec.Vec.deref v5
    let z1 ← in_a_row s5 s6
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ z1 ] : Array
        (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let values ←
      OldJoined.deal_loop0 { start := 1#usize, «end» := t } self.run.task.id
        self.run.task.old self.run.task.new.threshold self.run.task.new.order
        self.run.task.new.keys self.run.task.signers self.run.place
        self.run.numbers self.run.lasting self.run.fresh self.run.keys
        self.run.id old ret
    let i2 ← TAG * n
    let i3 ← n - t
    let i4 ← i3 + 1#usize
    let i5 ← POINT
    let i6 ← graupel.sharing.length i5
    let i7 ← i4 * i6
    let i8 ← i2 + i7
    let message := alloc.vec.Vec.with_capacity Std.U8 i8
    let v6 ← Run.dealt_tags self.run
    let s7 := alloc.vec.Vec.deref v6
    let message1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message s7
    let i9 ← n + 1#usize
    let message2 ←
      OldJoined.deal_loop1 { start := t, «end» := i9 } self.run.task.id
        self.run.task.old self.run.task.new.threshold self.run.task.new.order
        self.run.task.new.keys self.run.task.signers self.run.place
        self.run.numbers self.run.lasting self.run.fresh self.run.keys
        self.run.id ring old values message1
    ok (core.result.Result.Ok message2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame graupel.Abort) residual

/-- [graupel_reshare::start_new]:
    Source: 'graupel/reshare/src/lib.rs' -/
def start_new
  {E : Type} (host : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (index : Std.U8) (standing : Slice (Array Std.U8 129#usize))
  (group : graupel.key.GroupKey) (table : graupel.table.Table E)
  (old : Committee) (new : Committee) (task : Slice Std.U8)
  (seed : Array Std.U8 48#usize) :
  Result (core.result.Result (NewGreeted × (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let a ← graupel.table.Table.impl.hash table
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a group.table
  if b
  then ok (core.result.Result.Err graupel.Abort.WrongTable)
  else
    let r ← Task.decode group old new task
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if index < 1#u8
      then ok (core.result.Result.Err graupel.Abort.BadTask)
      else
        let i ← lift (UScalar.cast .Usize index)
        let i1 := alloc.vec.Vec.len new.keys
        if i > i1
        then ok (core.result.Result.Err graupel.Abort.BadTask)
        else
          let v ← kem_public_key host
          let i2 ← lift (UScalar.cast .Usize index)
          let i3 ← i2 - 1#usize
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) new.keys i3
          let b1 ←
            alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
          if b1
          then ok (core.result.Result.Err graupel.Abort.BadTask)
          else
            let a1 ← Committee.hash new
            let b2 ← place_taken standing a1 index
            if b2
            then ok (core.result.Result.Err graupel.Abort.BadTask)
            else
              let i4 := alloc.vec.Vec.len val.signers
              let i5 ← lift (UScalar.cast .Usize index)
              let i6 ← i4 + i5
              let place ← i6 - 1#usize
              let s ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) lasting
                  ()
              let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
              let run ← new_run val place s seed s1
              let (message, sent, secrets) ← Run.greet run
              let s2 ← lift (Array.to_slice host)
              let z ← graupel.key.held 64#usize s2
              let gk ← graupel.key.GroupKey.Insts.CoreCloneClone.clone group
              ok (core.result.Result.Ok
                ({ run, host := z, group := gk, sent, secrets }, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (NewGreeted × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        graupel.Abort) residual

/-- [graupel_reshare::{graupel_reshare::NewGreeted}::join]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewGreeted.join
  (self : NewGreeted) (reply : Slice Std.U8) :
  Result (core.result.Result (NewJoined × (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.host
  let s := alloc.vec.Vec.deref self.sent
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.secrets
  let s1 := alloc.vec.Vec.deref v
  let (r, r1) ← Run.keying self.run a reply s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let tags ← Run.joined_tags r1
    ok (core.result.Result.Ok ({ run := r1, group := self.group }, tags))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (NewJoined × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      graupel.Abort) residual

/-- [graupel_reshare::dealt_hold]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.dealt_hold_loop0_loop0.body
  (reply : Slice Std.U8) (j : Std.Usize) (due : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (wrong : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some b =>
    let i ← Array.index_usize due b
    let i1 ← TAG * j
    let i2 ← i1 + b
    let i3 ← Slice.index_usize reply i2
    let i4 ← lift (i ^^^ i3)
    let wrong1 ← lift (wrong ||| i4)
    ok (cont (iter1, wrong1))

/-- [graupel_reshare::dealt_hold]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def dealt_hold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (wrong : Std.U8) (j : Std.Usize) (due : Array Std.U8 32#usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1) => dealt_hold_loop0_loop0.body reply j due iter1
      wrong1)
    (iter, wrong)

/-- [graupel_reshare::dealt_hold]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.dealt_hold_loop0.body
  (a : Array Std.U8 64#usize) (c : Committee) (c1 : Committee)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (reply : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (wrong : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some j =>
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
    let due ←
      Run.tag_from
        {
          task := { id := a, old := c, new := c1, signers := v },
          place := i,
          numbers := v1,
          lasting := z,
          fresh := z1,
          keys := z2,
          id := a1
        } j s a1
    let wrong1 ←
      dealt_hold_loop0_loop0 { start := 0#usize, «end» := TAG } reply wrong j
        due
    ok (cont (iter1, wrong1))

/-- [graupel_reshare::dealt_hold]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def dealt_hold_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (c1 : Committee) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (reply : Slice Std.U8) (wrong : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1) => dealt_hold_loop0.body a c c1 v i v1 z z1 z2 a1
      reply iter1 wrong1)
    (iter, wrong)

/-- [graupel_reshare::dealt_hold]:
    Source: 'graupel/reshare/src/lib.rs' -/
def dealt_hold
  (run : Run) (reply : Slice Std.U8) :
  Result (core.result.Result Unit graupel.Abort)
  := do
  let i := alloc.vec.Vec.len run.task.signers
  let wrong ←
    dealt_hold_loop0 { start := 0#usize, «end» := i } run.task.id run.task.old
      run.task.new run.task.signers run.place run.numbers run.lasting 
      run.fresh run.keys run.id reply 0#u8
  let i1 ← core.hint.black_box wrong
  let b ← ct.open core.core.marker.CopyBool (i1 = 0#u8)
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err graupel.Abort.BadTag)

/-- [graupel_reshare::{graupel_reshare::NewJoined}::add]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.NewJoined.add_loop.body
  (a : Array Std.U8 64#usize) (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (ring : graupel_fhe.opening.Ring) (values : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (far : Bool)
  (point : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × Bool) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (point, read))
  | some j =>
    if far
    then
      if read
      then
        let (v3, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) point
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
        let i3 ← POINT
        let i4 ← graupel.sharing.length i3
        let s1 ← graupel.wire.piece values i4 j
        let (read1, s2) ←
          Run.add_padded
            {
              task :=
                {
                  id := a,
                  old := c,
                  new := { threshold := i, order := i1, keys := v },
                  signers := v1
                },
              place := i2,
              numbers := v2,
              lasting := z,
              fresh := z1,
              keys := z2,
              id := a1
            } ring s j s1
        let v4 := deref_mut_back1 s2
        let point1 := deref_mut_back v4
        ok (cont (iter1, true, point1, read1))
      else ok (cont (iter1, true, point, false))
    else
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) point
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
      let s1 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 112#u8, 111#u8, 105#u8, 110#u8, 116#u8 ]))
      let z3 ←
        Run.point_stream
          {
            task :=
              {
                id := a,
                old := c,
                new := { threshold := i, order := i1, keys := v },
                signers := v1
              },
            place := i2,
            numbers := v2,
            lasting := z,
            fresh := z1,
            keys := z2,
            id := a1
          } j s1
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z3
      let s2 := alloc.vec.Vec.deref v4
      let s3 ← graupel_fhe.opening.Ring.add ring s s2
      let v5 := deref_mut_back1 s3
      let point1 := deref_mut_back v5
      ok (cont (iter1, false, point1, read))

/-- [graupel_reshare::{graupel_reshare::NewJoined}::add]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.NewJoined.add_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (ring : graupel_fhe.opening.Ring) (far : Bool) (values : Slice Std.U8)
  (point : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (read : Bool) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × Bool)
  := do
  loop
    (fun (iter1, far1, point1, read1) => NewJoined.add_loop.body a c i i1 v v1
      i2 v2 z z1 z2 a1 ring values iter1 far1 point1 read1)
    (iter, far, point, read)

/-- [graupel_reshare::{graupel_reshare::NewJoined}::add]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewJoined.add
  (self : NewJoined) (ring : graupel_fhe.opening.Ring) (reply : Slice Std.U8) :
  Result (core.result.Result (NewAdded × (alloc.vec.Vec Std.U8)) graupel.Abort)
  := do
  let old := alloc.vec.Vec.len self.run.task.signers
  let i := alloc.vec.Vec.len self.run.task.signers
  let i1 ← self.run.place - i
  let index ← i1 + 1#usize
  let i2 ← lift (UScalar.cast .Usize self.run.task.new.threshold)
  let i3 := Slice.len reply
  let i4 ← TAG * old
  let (far, i5) ←
    if index >= i2
    then
      do
      let i6 ← POINT
      let i7 ← graupel.sharing.length i6
      let i8 ← old * i7
      ok (true, i8)
    else ok (false, 0#usize)
  let i6 ← i4 + i5
  if i3 != i6
  then ok (core.result.Result.Err graupel.Abort.Malformed)
  else
    let r ← dealt_hold self.run reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i7 ← TAG * old
      let values ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := i7 }
      let i8 ← POINT
      let i9 ← graupel_fhe.opening.LIMBS * i8
      let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i9
      let point ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let (point1, read) ←
        NewJoined.add_loop { start := 0#usize, «end» := old } self.run.task.id
          self.run.task.old self.run.task.new.threshold self.run.task.new.order
          self.run.task.new.keys self.run.task.signers self.run.place
          self.run.numbers self.run.lasting self.run.fresh self.run.keys
          self.run.id ring far values point true
      if read
      then
        let s ←
          lift (Array.to_slice
            (Array.make 7#usize [
              119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
              ]))
        let z ← Run.coins self.run s 0#usize self.run.id FRESH
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let s1 := alloc.vec.Vec.deref v1
        let fresh ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        ok (core.result.Result.Ok
          ({ run := self.run, group := self.group, point := point1 }, fresh))
      else ok (core.result.Result.Err graupel.Abort.Malformed)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (NewAdded × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        graupel.Abort) residual

/-- [graupel_reshare::weights_of]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.weights_of_loop.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I8)) (alloc.vec.Vec Std.I8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
        k
    let i1 ← lift (UScalar.hcast .I16 i)
    let i2 ← i1 - 128#i16
    let i3 ← lift (IScalar.cast .I8 i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [graupel_reshare::weights_of]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def weights_of_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec Std.I8) :
  Result (alloc.vec.Vec Std.I8)
  := do
  loop
    (fun (iter1, out1) => weights_of_loop.body bytes iter1 out1)
    (iter, out)

/-- [graupel_reshare::weights_of]:
    Source: 'graupel/reshare/src/lib.rs' -/
def weights_of
  (id : Array Std.U8 64#usize) (fresh : Slice Std.U8) :
  Result (alloc.vec.Vec Std.I8)
  := do
  let i ← WEIGHTS
  let i1 ← BLINDS * i
  let bytes ← hash.reshare_weights id fresh i1
  let i2 := alloc.vec.Vec.len bytes
  let out := alloc.vec.Vec.with_capacity Std.I8 i2
  let i3 := alloc.vec.Vec.len bytes
  weights_of_loop { start := 0#usize, «end» := i3 } bytes out

/-- [graupel_reshare::{graupel_reshare::NewAdded}::weigh]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.NewAdded.weigh_loop.body
  (a : Array Std.U8 64#usize) (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (view : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some other =>
    if other != i2
    then
      let s ←
        lift (Array.to_slice
          (Array.make 7#usize [
            119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
            ]))
      let a2 ←
        Run.tag
          {
            task :=
              {
                id := a,
                old := c,
                new := { threshold := i, order := i1, keys := v },
                signers := v1
              },
            place := i2,
            numbers := v2,
            lasting := z,
            fresh := z1,
            keys := z2,
            id := a1
          } other s view
      let s1 ← lift (Array.to_slice a2)
      let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s1
      ok (cont (iter1, tags1))
    else ok (cont (iter1, tags))

/-- [graupel_reshare::{graupel_reshare::NewAdded}::weigh]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.NewAdded.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (view : Array Std.U8 64#usize) (tags : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, tags1) => NewAdded.weigh_loop.body a c i i1 v v1 i2 v2 z z1 z2
      a1 view iter1 tags1)
    (iter, tags)

/-- [graupel_reshare::{graupel_reshare::NewAdded}::weigh]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewAdded.weigh
  (self : NewAdded) (reply : Slice Std.U8) :
  Result (core.result.Result (NewWeighed × (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let old := alloc.vec.Vec.len self.run.task.signers
  let n := alloc.vec.Vec.len self.run.task.new.keys
  let i := Slice.len reply
  let i1 ← FRESH * n
  if i != i1
  then ok (core.result.Result.Err graupel.Abort.Malformed)
  else
    let i2 ← self.run.place - old
    let s ← graupel.wire.piece reply FRESH i2
    let s1 ←
      lift (Array.to_slice
        (Array.make 7#usize [
          119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
          ]))
    let z ← Run.sent_coins self.run s1 self.run.id FRESH
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s2
    if b
    then ok (core.result.Result.Err graupel.Abort.OwnEntryChanged)
    else
      let view ← hash.reshare_view self.run.id reply
      let i3 ← old + n
      let tags ←
        NewAdded.weigh_loop { start := old, «end» := i3 } self.run.task.id
          self.run.task.old self.run.task.new.threshold self.run.task.new.order
          self.run.task.new.keys self.run.task.signers self.run.place
          self.run.numbers self.run.lasting self.run.fresh self.run.keys
          self.run.id view (alloc.vec.Vec.new Std.U8)
      let v1 ← weights_of self.run.id reply
      ok (core.result.Result.Ok
        ({
           run := self.run,
           group := self.group,
           point := self.point,
           view,
           weights := v1
         }, tags))

/-- [graupel_reshare::inner]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.inner_loop0_loop0.body
  (rho : Slice Std.I8) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Slice.index_usize rho k
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Slice.index_usize x k
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.I64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [graupel_reshare::inner]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def inner_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) (rho : Slice Std.I8)
  (x : Slice Std.U32) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => inner_loop0_loop0.body rho x iter1 sum1)
    (iter, sum)

/-- [graupel_reshare::inner]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.inner_loop0.body
  (weights : Slice Std.I8) (check : Std.Usize)
  (phases : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (limb : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some row =>
    let i ← check * graupel.table.ZERO_ROWS
    let i1 ← i + row
    let i2 ← graupel_fhe.opening.DEGREE
    let i3 ← i1 * i2
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I8) weights
        { start := i3 }
    let i4 ← graupel_fhe.opening.DEGREE
    let rho ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.I8) s { «end» := i4 }
    let z ← Slice.index_usize phases row
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i5 ← graupel_fhe.opening.DEGREE
    let i6 ← limb * i5
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i6 }
    let i7 ← graupel_fhe.opening.DEGREE
    let x ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s1
        { «end» := i7 }
    let i8 ← graupel_fhe.opening.DEGREE
    let sum1 ← inner_loop0_loop0 { start := 0#usize, «end» := i8 } sum rho x
    ok (cont (iter1, sum1))

/-- [graupel_reshare::inner]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def inner_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I8)
  (check : Std.Usize)
  (phases : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (limb : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => inner_loop0.body weights check phases limb iter1
      sum1)
    (iter, sum)

/-- [graupel_reshare::inner]:
    Source: 'graupel/reshare/src/lib.rs' -/
@[reducible]
def inner
  (weights : Slice Std.I8) (check : Std.Usize)
  (phases : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (limb : Std.Usize) :
  Result Std.I64
  := do
  inner_loop0 { start := 0#usize, «end» := graupel.table.ZERO_ROWS } weights
    check phases limb 0#i64

/-- [graupel_reshare::cut]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.cut_loop.body
  (x : Slice Std.U32) (start : Std.Usize) («end» : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← i * count
    let i2 ← i1 + start
    let i3 ← i * count
    let i4 ← i3 + «end»
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := i2, «end» := i4 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel_reshare::cut]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def cut_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (start : Std.Usize) («end» : Std.Usize) (count : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => cut_loop.body x start «end» count iter1 out1)
    (iter, out)

/-- [graupel_reshare::cut]:
    Source: 'graupel/reshare/src/lib.rs' -/
def cut
  (x : Slice Std.U32) (start : Std.Usize) («end» : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len x
  let count ← i / graupel_fhe.opening.LIMBS
  let i1 ← «end» - start
  let i2 ← graupel_fhe.opening.LIMBS * i1
  let v := alloc.vec.Vec.with_capacity Std.U32 i2
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  cut_loop { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } x start
    «end» count out

/-- [graupel_reshare::list_of]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.list_of_loop0.body
  (ring : graupel_fhe.opening.Ring)
  (zero : Array graupel_fhe.opening.Ciphertext 3#usize)
  (share : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phases)
  | some row =>
    let c ← Array.index_usize zero row
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c.c1
    let s := alloc.vec.Vec.deref v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) share
    let s1 := alloc.vec.Vec.deref v1
    let phase ← graupel_fhe.opening.Ring.mul ring s s1
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) phase
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let c1 ← Array.index_usize zero row
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c1.c0
    let s3 := alloc.vec.Vec.deref v3
    let s4 ← graupel_fhe.opening.Ring.add ring s2 s3
    let v4 := deref_mut_back1 s4
    let phase1 := deref_mut_back v4
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) phase1
    let s5 := alloc.vec.Vec.deref v5
    let i ← graupel_fhe.opening.DEGREE
    let z ← graupel_fhe.opening.Ring.residues ring s5 i
    let phases1 ← alloc.vec.Vec.push phases z
    ok (cont (iter1, phases1))

/-- [graupel_reshare::list_of]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def list_of_loop0
  (iter : core.ops.range.Range Std.Usize) (ring : graupel_fhe.opening.Ring)
  (zero : Array graupel_fhe.opening.Ciphertext 3#usize)
  (share : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, phases1) => list_of_loop0.body ring zero share iter1 phases1)
    (iter, phases)

/-- [graupel_reshare::list_of]: loop body 2:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.list_of_loop1_loop0.body
  (weights : Slice Std.I8)
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (limb : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some check =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let s := alloc.vec.Vec.deref phases
    let i ← inner weights check s limb
    let i1 ← lift (IScalar.cast .I128 i)
    let i2 ← Array.index_usize graupel_fhe.opening.PRIMES limb
    let i3 ← arith.residue i1 i2
    let v1 ← alloc.vec.Vec.push v i3
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel_reshare::list_of]: loop 2:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def list_of_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I8)
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (limb : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => list_of_loop1_loop0.body weights phases limb iter1
      out1)
    (iter, out)

/-- [graupel_reshare::list_of]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.list_of_loop1.body
  (weights : Slice Std.I8)
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some limb =>
    let out1 ←
      list_of_loop1_loop0 { start := 0#usize, «end» := BLINDS } weights phases
        out limb
    ok (cont (iter1, out1))

/-- [graupel_reshare::list_of]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def list_of_loop1
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I8)
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => list_of_loop1.body weights phases iter1 out1)
    (iter, out)

/-- [graupel_reshare::list_of]:
    Source: 'graupel/reshare/src/lib.rs' -/
def list_of
  (ring : graupel_fhe.opening.Ring)
  (zero : Array graupel_fhe.opening.Ciphertext 3#usize) (point : Slice Std.U32)
  (weights : Slice Std.I8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← graupel_fhe.opening.DEGREE
  let z ← cut point 0#usize i
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let share ← graupel_fhe.opening.Ring.from_residues ring s
  let phases :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
      graupel.table.ZERO_ROWS
  let phases1 ←
    list_of_loop0 { start := 0#usize, «end» := graupel.table.ZERO_ROWS } ring
      zero share phases
  let i1 ← graupel_fhe.opening.LIMBS * BLINDS
  let v1 := alloc.vec.Vec.with_capacity Std.U32 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let out1 ←
    list_of_loop1 { start := 0#usize, «end» := graupel_fhe.opening.LIMBS }
      weights phases1 out
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out1
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let i2 ← graupel_fhe.opening.DEGREE
  let i3 ← POINT
  let z1 ← cut point i2 i3
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z1
  let s2 := alloc.vec.Vec.deref v3
  let s3 ← graupel_fhe.opening.Ring.add ring s1 s2
  let v4 := deref_mut_back1 s3
  ok (deref_mut_back v4)

/-- [graupel_reshare::tags_hold_new]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.tags_hold_new_loop0_loop0.body
  (reply : Slice Std.U8) («at» : Std.Usize) (due : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (wrong : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some b =>
    let i ← Array.index_usize due b
    let i1 ← TAG * «at»
    let i2 ← i1 + b
    let i3 ← Slice.index_usize reply i2
    let i4 ← lift (i ^^^ i3)
    let wrong1 ← lift (wrong ||| i4)
    ok (cont (iter1, wrong1))

/-- [graupel_reshare::tags_hold_new]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def tags_hold_new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (wrong : Std.U8) («at» : Std.Usize) (due : Array Std.U8 32#usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1) => tags_hold_new_loop0_loop0.body reply «at» due iter1
      wrong1)
    (iter, wrong)

/-- [graupel_reshare::tags_hold_new]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.tags_hold_new_loop0.body
  (t : Task) (i : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (reply : Slice Std.U8) («name» : Slice Std.U8) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (wrong : Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.Usize)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some other =>
    if other != i
    then
      let due ←
        Run.tag_from
          {
            task := t,
            place := i,
            numbers := v,
            lasting := z,
            fresh := z1,
            keys := z2,
            id := a
          } other «name» view
      let wrong1 ←
        tags_hold_new_loop0_loop0 { start := 0#usize, «end» := TAG } reply
          wrong «at» due
      let at1 ← «at» + 1#usize
      ok (cont (iter1, wrong1, at1))
    else ok (cont (iter1, wrong, «at»))

/-- [graupel_reshare::tags_hold_new]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def tags_hold_new_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Task) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (reply : Slice Std.U8) («name» : Slice Std.U8) (view : Array Std.U8 64#usize)
  (wrong : Std.U8) («at» : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1, at1) => tags_hold_new_loop0.body t i v z z1 z2 a reply
      «name» view iter1 wrong1 at1)
    (iter, wrong, «at»)

/-- [graupel_reshare::tags_hold_new]:
    Source: 'graupel/reshare/src/lib.rs' -/
def tags_hold_new
  (run : Run) (reply : Slice Std.U8) («name» : Slice Std.U8)
  (view : Array Std.U8 64#usize) (old : Std.Usize) :
  Result (core.result.Result Unit graupel.Abort)
  := do
  let i := alloc.vec.Vec.len run.numbers
  let n ← i - old
  let i1 := Slice.len reply
  let i2 ← n - 1#usize
  let i3 ← TAG * i2
  if i1 != i3
  then ok (core.result.Result.Err graupel.Abort.Malformed)
  else
    let i4 ← old + n
    let wrong ←
      tags_hold_new_loop0 { start := old, «end» := i4 } run.task run.place
        run.numbers run.lasting run.fresh run.keys run.id reply «name» view
        0#u8 0#usize
    let i5 ← core.hint.black_box wrong
    let b ← ct.open core.core.marker.CopyBool (i5 = 0#u8)
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err graupel.Abort.BadTag)

/-- [graupel_reshare::{graupel_reshare::NewWeighed}::list]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewWeighed.list
  {E : Type} (self : NewWeighed) (table : graupel.table.Table E)
  (reply : Slice Std.U8) :
  Result (core.result.Result (NewListed × (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let a ← graupel.table.Table.impl.hash table
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a
      self.group.table
  if b
  then ok (core.result.Result.Err graupel.Abort.WrongTable)
  else
    let old := alloc.vec.Vec.len self.run.task.signers
    let s ←
      lift (Array.to_slice
        (Array.make 7#usize [
          119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
          ]))
    let r ← tags_hold_new self.run reply s self.view old
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ← graupel.table.Table.impl.ring table
      let a1 ← graupel.table.Table.impl.zero_rows table
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) self.point
      let s1 := alloc.vec.Vec.deref v
      let s2 := alloc.vec.Vec.deref self.weights
      let own ← list_of r1 a1 s1 s2
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) own
      let s3 := alloc.vec.Vec.deref v1
      let z ← graupel.sharing.write s3
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s4 := alloc.vec.Vec.deref v2
      let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      let s5 := alloc.vec.Vec.deref message
      ct.open_slice core.marker.CopyU8 s5
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) self.point
      let s6 := alloc.vec.Vec.deref v3
      let i ← graupel_fhe.opening.DEGREE
      let share ← cut s6 0#usize i
      let sent ← alloc.vec.CloneVec.clone core.clone.CloneU8 message
      ok (core.result.Result.Ok
        ({
           run := self.run,
           group := self.group,
           share,
           view := self.view,
           list := sent
         }, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (NewListed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        graupel.Abort) residual

/-- [graupel_reshare::one_polynomial]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.one_polynomial_loop0.body
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k =>
    let i ← lift (UScalar.cast .U8 k)
    let i1 ← i + 1#u8
    let points1 ← alloc.vec.Vec.push points i1
    ok (cont (iter1, points1))

/-- [graupel_reshare::one_polynomial]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def one_polynomial_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, points1) => one_polynomial_loop0.body iter1 points1)
    (iter, points)

/-- [graupel_reshare::one_polynomial]: loop body 2:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.one_polynomial_loop1_loop0.body
  (points : alloc.vec.Vec Std.U8) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 6#usize))) (alloc.vec.Vec (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some a =>
    let s := alloc.vec.Vec.deref points
    let i ← lift (UScalar.cast .U8 k)
    let i1 ← i + 1#u8
    let i2 ← lift (UScalar.cast .U8 a)
    let i3 ← i2 + 1#u8
    let a1 ← graupel.sharing.lagrange s i1 i3
    let weights1 ← alloc.vec.Vec.push weights a1
    ok (cont (iter1, weights1))

/-- [graupel_reshare::one_polynomial]: loop 2:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def one_polynomial_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8)
  (k : Std.Usize) (weights : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, weights1) => one_polynomial_loop1_loop0.body points k iter1
      weights1)
    (iter, weights)

/-- [graupel_reshare::one_polynomial]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.one_polynomial_loop1.body
  (ring : graupel_fhe.opening.Ring)
  (lists : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (t : Std.Usize)
  (points : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some k =>
    let weights := alloc.vec.Vec.with_capacity (Array Std.U64 6#usize) t
    let weights1 ←
      one_polynomial_loop1_loop0 { start := 0#usize, «end» := t } points k
        weights
    if holds
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice (zeroize.Zeroizing
          (alloc.vec.Vec Std.U32))) lists { «end» := t }
      let s1 := alloc.vec.Vec.deref weights1
      let z ← graupel_fhe.opening.Ring.combine ring s s1
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
          v ()
      let z1 ← Slice.index_usize lists k
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z1
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
          v1 ()
      let holds1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 s2 s3
      ok (cont (iter1, holds1))
    else ok (cont (iter1, false))

/-- [graupel_reshare::one_polynomial]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def one_polynomial_loop1
  (iter : core.ops.range.Range Std.Usize) (ring : graupel_fhe.opening.Ring)
  (lists : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (t : Std.Usize)
  (points : alloc.vec.Vec Std.U8) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => one_polynomial_loop1.body ring lists t points iter1
      holds1)
    (iter, holds)

/-- [graupel_reshare::one_polynomial]:
    Source: 'graupel/reshare/src/lib.rs' -/
def one_polynomial
  (ring : graupel_fhe.opening.Ring)
  (lists : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (t : Std.Usize) :
  Result Bool
  := do
  let points := alloc.vec.Vec.with_capacity Std.U8 t
  let points1 ← one_polynomial_loop0 { start := 0#usize, «end» := t } points
  let i := Slice.len lists
  one_polynomial_loop1 { start := t, «end» := i } ring lists t points1 true

/-- [graupel_reshare::inverse_mod]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.inverse_mod_loop.body
  (p : Std.U64) (result : Std.U64) (base : Std.U64) (e : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64 × Std.U64) Std.U64)
  := do
  if e > 0#u64
  then
    let i ← lift (e &&& 1#u64)
    let result1 ←
      if i = 1#u64
      then
        do
        let i1 ← lift (UScalar.cast .U128 result)
        let i2 ← lift (UScalar.cast .U128 base)
        let i3 ← i1 * i2
        let i4 ← lift (UScalar.cast .U128 p)
        let i5 ← i3 % i4
        ok (UScalar.cast .U64 i5)
      else ok result
    let i1 ← lift (UScalar.cast .U128 base)
    let i2 ← lift (UScalar.cast .U128 base)
    let i3 ← i1 * i2
    let i4 ← lift (UScalar.cast .U128 p)
    let i5 ← i3 % i4
    let base1 ← lift (UScalar.cast .U64 i5)
    let e1 ← e >>> 1#i32
    ok (cont (result1, base1, e1))
  else ok (done result)

/-- [graupel_reshare::inverse_mod]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def inverse_mod_loop
  (p : Std.U64) (result : Std.U64) (base : Std.U64) (e : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (result1, base1, e1) => inverse_mod_loop.body p result1 base1 e1)
    (result, base, e)

/-- [graupel_reshare::inverse_mod]:
    Source: 'graupel/reshare/src/lib.rs' -/
def inverse_mod (x : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let base ← x % p
  let e ← p - 2#u64
  inverse_mod_loop p 1#u64 base e

/-- [graupel_reshare::lifted]:
    Source: 'graupel/reshare/src/lib.rs' -/
def lifted
  (values : Slice Std.U32) (place : Std.Usize) (limb : Std.Usize) :
  Result Std.U128
  := do
  let i ← limb * BLINDS
  let i1 ← i + place
  let i2 ← Slice.index_usize values i1
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← CAP
  let i5 ← i3 + i4
  let i6 ← i5 - 1#u128
  let i7 ← Array.index_usize graupel_fhe.opening.PRIMES limb
  let i8 ← lift (UScalar.cast .U128 i7)
  i6 % i8

/-- [graupel_reshare::small_value]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.small_value_loop.body
  (values : Slice Std.U32) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U128) (product : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × Std.U128)
    Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some limb =>
    let i ← Array.index_usize graupel_fhe.opening.PRIMES limb
    let p ← lift (UScalar.cast .U128 i)
    let i1 ← product % p
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (UScalar.cast .U64 p)
    let i4 ← inverse_mod i2 i3
    let inverse ← lift (UScalar.cast .U128 i4)
    let i5 ← lifted values place limb
    let i6 ← i5 + p
    let i7 ← x % p
    let i8 ← i6 - i7
    let i9 ← i8 * inverse
    let digit ← i9 % p
    let i10 ← digit * product
    let x1 ← x + i10
    let product1 ← product * p
    ok (cont (iter1, x1, product1))

/-- [graupel_reshare::small_value]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def small_value_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (place : Std.Usize) (x : Std.U128) (product : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, x1, product1) => small_value_loop.body values place iter1 x1
      product1)
    (iter, x, product)

/-- [graupel_reshare::small_value]:
    Source: 'graupel/reshare/src/lib.rs' -/
def small_value
  (values : Slice Std.U32) (place : Std.Usize) : Result Bool := do
  let x ←
    small_value_loop { start := 0#usize, «end» := 4#usize } values place 0#u128
      1#u128
  let i ← CAP
  let i1 ← 2#u128 * i
  let i2 ← i1 - 1#u128
  if x < i2
  then
    let i3 ← Array.index_usize graupel_fhe.opening.PRIMES 4#usize
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← x % i4
    let i6 ← lifted values place 4#usize
    if i5 = i6
    then
      let i7 ← Array.index_usize graupel_fhe.opening.PRIMES 5#usize
      let i8 ← lift (UScalar.cast .U128 i7)
      let i9 ← x % i8
      let i10 ← lifted values place 5#usize
      ok (i9 = i10)
    else ok false
  else ok false

/-- [graupel_reshare::small_at_zero]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.small_at_zero_loop0.body
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k =>
    let i ← lift (UScalar.cast .U8 k)
    let i1 ← i + 1#u8
    let points1 ← alloc.vec.Vec.push points i1
    ok (cont (iter1, points1))

/-- [graupel_reshare::small_at_zero]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def small_at_zero_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, points1) => small_at_zero_loop0.body iter1 points1)
    (iter, points)

/-- [graupel_reshare::small_at_zero]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.small_at_zero_loop1.body
  (points : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 6#usize))) (alloc.vec.Vec (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some a =>
    let s := alloc.vec.Vec.deref points
    let i ← lift (UScalar.cast .U8 a)
    let i1 ← i + 1#u8
    let a1 ← graupel.sharing.lagrange s 0#u8 i1
    let weights1 ← alloc.vec.Vec.push weights a1
    ok (cont (iter1, weights1))

/-- [graupel_reshare::small_at_zero]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def small_at_zero_loop1
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U8)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, weights1) => small_at_zero_loop1.body points iter1 weights1)
    (iter, weights)

/-- [graupel_reshare::small_at_zero]: loop body 2:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.small_at_zero_loop2.body
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (small : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some place =>
    if small
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) values
      let s := alloc.vec.Vec.deref v
      let small1 ← small_value s place
      ok (cont (iter1, small1))
    else ok (cont (iter1, false))

/-- [graupel_reshare::small_at_zero]: loop 2:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def small_at_zero_loop2
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (small : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, small1) => small_at_zero_loop2.body values iter1 small1)
    (iter, small)

/-- [graupel_reshare::small_at_zero]:
    Source: 'graupel/reshare/src/lib.rs' -/
def small_at_zero
  (ring : graupel_fhe.opening.Ring)
  (lists : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (t : Std.Usize) :
  Result Bool
  := do
  let points := alloc.vec.Vec.with_capacity Std.U8 t
  let points1 ← small_at_zero_loop0 { start := 0#usize, «end» := t } points
  let weights := alloc.vec.Vec.with_capacity (Array Std.U64 6#usize) t
  let weights1 ←
    small_at_zero_loop1 { start := 0#usize, «end» := t } points1 weights
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) lists { «end» := t }
  let s1 := alloc.vec.Vec.deref weights1
  let values ← graupel_fhe.opening.Ring.combine ring s s1
  small_at_zero_loop2 { start := 0#usize, «end» := BLINDS } values true

/-- [graupel_reshare::read_lists]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.read_lists_loop.body
  (reply : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × Bool) ((alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lists, read))
  | some k =>
    let i ← graupel.sharing.length BLINDS
    let s ← graupel.wire.piece reply i k
    let r ← graupel.sharing.read s BLINDS
    match r with
    | core.result.Result.Ok list =>
      let lists1 ← alloc.vec.Vec.push lists list
      ok (cont (iter1, lists1, read))
    | core.result.Result.Err _ => ok (cont (iter1, lists, false))

/-- [graupel_reshare::read_lists]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def read_lists_loop
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (lists : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (read : Bool) :
  Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) × Bool)
  := do
  loop
    (fun (iter1, lists1, read1) => read_lists_loop.body reply iter1 lists1
      read1)
    (iter, lists, read)

/-- [graupel_reshare::read_lists]:
    Source: 'graupel/reshare/src/lib.rs' -/
def read_lists
  (reply : Slice Std.U8) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32))) graupel.Abort)
  := do
  let i := Slice.len reply
  let i1 ← graupel.sharing.length BLINDS
  let i2 ← n * i1
  if i != i2
  then ok (core.result.Result.Err graupel.Abort.Malformed)
  else
    let lists :=
      alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) n
    let (lists1, read) ←
      read_lists_loop { start := 0#usize, «end» := n } reply lists true
    if read
    then ok (core.result.Result.Ok lists1)
    else ok (core.result.Result.Err graupel.Abort.Malformed)

/-- [graupel_reshare::new_handle]:
    Source: 'graupel/reshare/src/lib.rs' -/
def new_handle
  (view : Array Std.U8 64#usize) (lists : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  hash.reshare_handle view lists

/-- [graupel_reshare::moved]:
    Source: 'graupel/reshare/src/lib.rs' -/
def moved
  (group : graupel.key.GroupKey) (handle : Array Std.U8 64#usize)
  (threshold : Std.Usize) (parties : Std.Usize) :
  Result graupel.key.GroupKey
  := do
  let threshold1 ← lift (UScalar.cast .U8 threshold)
  let parties1 ← lift (UScalar.cast .U8 parties)
  ok { group with handle, threshold := threshold1, parties := parties1 }

/-- [graupel_reshare::{graupel_reshare::NewListed}::store]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.NewListed.store_loop0.body
  (a : Array Std.U8 64#usize) (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (handle : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (expected : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags, expected))
  | some other =>
    if other != i2
    then
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) tags
      let s ←
        lift (Array.to_slice
          (Array.make 6#usize [
            115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8
            ]))
      let a2 ←
        Run.tag
          {
            task :=
              {
                id := a,
                old := c,
                new := { threshold := i, order := i1, keys := v },
                signers := v1
              },
            place := i2,
            numbers := v2,
            lasting := z,
            fresh := z1,
            keys := z2,
            id := a1
          } other s handle
      let s1 ← lift (Array.to_slice a2)
      let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s1
      let (v5, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) expected
      let s2 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8
            ]))
      let a3 ←
        Run.tag_from
          {
            task :=
              {
                id := a,
                old := c,
                new := { threshold := i, order := i1, keys := v },
                signers := v1
              },
            place := i2,
            numbers := v2,
            lasting := z,
            fresh := z1,
            keys := z2,
            id := a1
          } other s2 handle
      let s3 ← lift (Array.to_slice a3)
      let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s3
      let expected1 := deref_mut_back1 v6
      let tags1 := deref_mut_back v4
      ok (cont (iter1, tags1, expected1))
    else ok (cont (iter1, tags, expected))

/-- [graupel_reshare::{graupel_reshare::NewListed}::store]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.NewListed.store_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (handle : Array Std.U8 64#usize)
  (tags : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (expected : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, tags1, expected1) => NewListed.store_loop0.body a c i i1 v v1
      i2 v2 z z1 z2 a1 handle iter1 tags1 expected1)
    (iter, tags, expected)

/-- [graupel_reshare::{graupel_reshare::NewListed}::store]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.NewListed.store_loop1.body
  (a : Array Std.U8 64#usize) (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (old : Std.Usize) (party : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pair_keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pair_keys)
  | some j =>
    let i3 ← lift (UScalar.cast .Usize party)
    if j != i3
    then
      let i4 ← lift (UScalar.cast .Usize party)
      let (low, high) ←
        if j < i4
        then do
             let i5 ← lift (UScalar.cast .Usize party)
             ok (j, i5)
        else do
             let i5 ← lift (UScalar.cast .Usize party)
             ok (i5, j)
      let i5 ← old + j
      let i6 ← i5 - 1#usize
      let s ←
        Run.key
          {
            task :=
              {
                id := a,
                old := c,
                new := { threshold := i, order := i1, keys := v },
                signers := v1
              },
            place := i2,
            numbers := v2,
            lasting := z,
            fresh := z1,
            keys := z2,
            id := a1
          } i6
      let a2 ← hash.stored_pair_key s a1 low high
      let key ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) pair_keys
      let i7 ← j - 1#usize
      let i8 ← graupel.pads.PAIR_KEY * i7
      let i9 ← graupel.pads.PAIR_KEY * j
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v3 { start := i8, «end» := i9 }
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) key
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
      let v4 := index_mut_back s3
      let pair_keys1 := deref_mut_back v4
      ok (cont (iter1, pair_keys1))
    else ok (cont (iter1, pair_keys))

/-- [graupel_reshare::{graupel_reshare::NewListed}::store]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.NewListed.store_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (old : Std.Usize) (party : Std.U8)
  (pair_keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, pair_keys1) => NewListed.store_loop1.body a c i i1 v v1 i2 v2
      z z1 z2 a1 old party iter1 pair_keys1)
    (iter, pair_keys)

/-- [graupel_reshare::{graupel_reshare::NewListed}::store]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewListed.store
  (self : NewListed) (ring : graupel_fhe.opening.Ring)
  (standing : Slice (Array Std.U8 129#usize)) (reply : Slice Std.U8) :
  Result (core.result.Result (graupel.key.KeyShare × NewStored ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) graupel.Abort)
  := do
  let old := alloc.vec.Vec.len self.run.task.signers
  let n := alloc.vec.Vec.len self.run.task.new.keys
  let t ← lift (UScalar.cast .Usize self.run.task.new.threshold)
  let committee ← Committee.hash self.run.task.new
  let i ← self.run.place - old
  let i1 ← i + 1#usize
  let party ← lift (UScalar.cast .U8 i1)
  let b ← place_taken standing committee party
  if b
  then ok (core.result.Result.Err graupel.Abort.BadTask)
  else
    let r ← read_lists reply n
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 := alloc.vec.Vec.len self.list
      let i3 ← self.run.place - old
      let s ← graupel.wire.piece reply i2 i3
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          self.list ()
      let b1 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1
      if b1
      then ok (core.result.Result.Err graupel.Abort.OwnEntryChanged)
      else
        let s2 := alloc.vec.Vec.deref val
        let b2 ← one_polynomial ring s2 t
        if b2
        then
          let s3 := alloc.vec.Vec.deref val
          let b3 ← small_at_zero ring s3 t
          if b3
          then
            let handle ← new_handle self.view reply
            let i4 ← TAG * n
            let v := alloc.vec.Vec.with_capacity Std.U8 i4
            let tags ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
            let i5 ← TAG * n
            let v1 := alloc.vec.Vec.with_capacity Std.U8 i5
            let expected ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
            let i6 ← old + n
            let (tags1, expected1) ←
              NewListed.store_loop0 { start := old, «end» := i6 }
                self.run.task.id self.run.task.old self.run.task.new.threshold
                self.run.task.new.order self.run.task.new.keys
                self.run.task.signers self.run.place self.run.numbers
                self.run.lasting self.run.fresh self.run.keys self.run.id
                handle tags expected
            let group ← moved self.group handle t n
            let i7 ← graupel.pads.PAIR_KEY * n
            let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i7
            let pair_keys ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
            let i8 ← n + 1#usize
            let pair_keys1 ←
              NewListed.store_loop1 { start := 1#usize, «end» := i8 }
                self.run.task.id self.run.task.old self.run.task.new.threshold
                self.run.task.new.order self.run.task.new.keys
                self.run.task.signers self.run.place self.run.numbers
                self.run.lasting self.run.fresh self.run.keys self.run.id old
                party pair_keys
            let v3 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) self.share
            let s4 := alloc.vec.Vec.deref v3
            let z ← graupel.sharing.write s4
            let v4 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s5 := alloc.vec.Vec.deref v4
            let v5 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) pair_keys1
            let s6 := alloc.vec.Vec.deref v5
            let a ← hash.record s5 s6
            let record ←
              zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
            let v6 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) self.run.lasting
            let s7 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
                Std.U8) v6 ()
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) record
            let coin_key ← hash.reshare_coin_key s7 handle a1
            let share ←
              graupel.key.KeyShare.new group party self.share pair_keys1
                coin_key self.run.task.new.order committee self.group.handle
            let v7 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) tags1
            let s8 := alloc.vec.Vec.deref v7
            let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
            let sent ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v8
            ok (core.result.Result.Ok (share,
              { handle, party, sent, expected := expected1 }, tags1))
          else ok (core.result.Result.Err graupel.Abort.SharesFalse)
        else ok (core.result.Result.Err graupel.Abort.SharesInconsistent)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (graupel.key.KeyShare × NewStored × (zeroize.Zeroizing (alloc.vec.Vec
        Std.U8))) (core.convert.FromSame graupel.Abort) residual

/-- [graupel_reshare::{graupel_reshare::NewStored}::encode]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewStored.encode
  (self : NewStored) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.sent
  let i := alloc.vec.Vec.len v
  let i1 ← 66#usize + i
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.expected
  let i2 := alloc.vec.Vec.len v1
  let i3 ← i1 + i2
  let v2 := alloc.vec.Vec.with_capacity Std.U8 i3
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let s ← lift (Array.to_slice self.handle)
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
  let out1 := deref_mut_back v4
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v6 ← alloc.vec.Vec.push v5 self.party
  let out2 := deref_mut_back1 v6
  let (v7, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.sent
  let i4 := alloc.vec.Vec.len v8
  let i5 ← i4 / TAG
  let i6 ← lift (UScalar.cast .U8 i5)
  let v9 ← alloc.vec.Vec.push v7 i6
  let out3 := deref_mut_back2 v9
  let (v10, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.sent
  let s1 := alloc.vec.Vec.deref v11
  let v12 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v10 s1
  let out4 := deref_mut_back3 v12
  let (v13, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let v14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.expected
  let s2 := alloc.vec.Vec.deref v14
  let v15 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v13 s2
  ok (deref_mut_back4 v15)

/-- [graupel_reshare::{graupel_reshare::NewStored}::decode]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewStored.decode
  (bytes : Slice Std.U8) :
  Result (core.result.Result NewStored graupel.Abort)
  := do
  let i := Slice.len bytes
  if i < 66#usize
  then ok (core.result.Result.Err graupel.Abort.Malformed)
  else
    let i1 ← Slice.index_usize bytes 65#usize
    if i1 = 0#u8
    then ok (core.result.Result.Err graupel.Abort.Malformed)
    else
      let i2 := Slice.len bytes
      let i3 ← 2#usize * TAG
      let i4 ← Slice.index_usize bytes 65#usize
      let i5 ← lift (UScalar.cast .Usize i4)
      let i6 ← i3 * i5
      let i7 ← 66#usize + i6
      if i2 != i7
      then ok (core.result.Result.Err graupel.Abort.Malformed)
      else
        let i8 ← Slice.index_usize bytes 65#usize
        let i9 ← lift (UScalar.cast .Usize i8)
        let count ← TAG * i9
        let handle := Array.repeat 64#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut handle)
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
            { «end» := 64#usize }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let i10 ← 66#usize + count
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
            { start := i10 }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        let expected ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
        let i11 ← 66#usize + count
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := 66#usize, «end» := i11 }
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
        let sent ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
        let handle1 := to_slice_mut_back s2
        let i12 ← Slice.index_usize bytes 64#usize
        ok (core.result.Result.Ok
          { handle := handle1, party := i12, sent, expected })

/-- [graupel_reshare::{graupel_reshare::NewStored}::sent]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewStored.impl.sent (self : NewStored) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.sent
  ok (alloc.vec.Vec.deref v)

/-- [graupel_reshare::{graupel_reshare::NewStored}::finish]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.NewStored.finish_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (wrong : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some b =>
    let i ← Slice.index_usize reply b
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v b
    let i2 ← lift (i ^^^ i1)
    let wrong1 ← lift (wrong ||| i2)
    ok (cont (iter1, wrong1))

/-- [graupel_reshare::{graupel_reshare::NewStored}::finish]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.NewStored.finish_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (reply : Slice Std.U8)
  (wrong : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1) => NewStored.finish_loop.body z reply iter1 wrong1)
    (iter, wrong)

/-- [graupel_reshare::{graupel_reshare::NewStored}::finish]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.NewStored.finish
  (self : NewStored) (share : graupel.key.KeyShare) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit graupel.Abort) × graupel.key.KeyShare)
  := do
  let gk ← graupel.key.KeyShare.impl.group share
  let i ← lift (UScalar.cast .Usize gk.parties)
  let others ← i - 1#usize
  let gk1 ← graupel.key.KeyShare.impl.group share
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 gk1.handle
      self.handle
  if b
  then ok (core.result.Result.Err graupel.Abort.BadTask, share)
  else
    let i1 ← graupel.key.KeyShare.impl.party share
    if i1 != self.party
    then ok (core.result.Result.Err graupel.Abort.BadTask, share)
    else
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.expected
      let i2 := alloc.vec.Vec.len v
      let i3 ← TAG * others
      if i2 != i3
      then ok (core.result.Result.Err graupel.Abort.BadTask, share)
      else
        let i4 := Slice.len reply
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.expected
        let i5 := alloc.vec.Vec.len v1
        if i4 != i5
        then ok (core.result.Result.Err graupel.Abort.Malformed, share)
        else
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) self.expected
          let i6 := Slice.len reply
          let i7 ← TAG / 2#usize
          let i8 ← i6 - i7
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) v2 { start := i8 }
          let i9 ← graupel.key.zero s
          let i10 ← core.hint.black_box i9
          let b1 ← ct.open core.core.marker.CopyBool (i10 = 1#u16)
          if b1
          then ok (core.result.Result.Err graupel.Abort.Malformed, share)
          else
            let i11 := Slice.len reply
            let wrong ←
              NewStored.finish_loop { start := 0#usize, «end» := i11 }
                self.expected reply 0#u8
            let i12 ← core.hint.black_box wrong
            let b2 ← ct.open core.core.marker.CopyBool (i12 = 0#u8)
            if b2
            then
              let share1 ← graupel.key.KeyShare.set_mark share
              ok (core.result.Result.Ok (), share1)
            else ok (core.result.Result.Err graupel.Abort.BadTag, share)

/-- [graupel_reshare::sized]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.sized_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (old : Std.Usize)
  (from_old : Std.Usize) (from_new : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fit)
  | some k =>
    if fit
    then
      let v ← Slice.index_usize messages k
      let i := alloc.vec.Vec.len v
      let from_old1 ← if k < old
                      then ok from_old
                      else ok from_new
      ok (cont (iter1, i = from_old1))
    else ok (cont (iter1, false))

/-- [graupel_reshare::sized]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (old : Std.Usize)
  (from_old : Std.Usize) (from_new : Std.Usize) (fit : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fit1) => sized_loop.body messages old from_old from_new iter1
      fit1)
    (iter, fit)

/-- [graupel_reshare::sized]:
    Source: 'graupel/reshare/src/lib.rs' -/
def sized
  (messages : Slice (alloc.vec.Vec Std.U8)) (old : Std.Usize)
  (from_old : Std.Usize) (new : Std.Usize) (from_new : Std.Usize) :
  Result (core.result.Result Unit graupel.Abort)
  := do
  let i := Slice.len messages
  let i1 ← old + new
  if i != i1
  then ok (core.result.Result.Err graupel.Abort.Malformed)
  else
    let i2 := Slice.len messages
    let fit ←
      sized_loop { start := 0#usize, «end» := i2 } messages old from_old
        from_new true
    if fit
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err graupel.Abort.Malformed)

/-- [graupel_reshare::slot]:
    Source: 'graupel/reshare/src/lib.rs' -/
def slot («from» : Std.Usize) («to» : Std.Usize) : Result Std.Usize := do
  if «to» > «from»
  then «to» - 1#usize
  else ok «to»

/-- [graupel_reshare::tags_to]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.tags_to_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (reply : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reply)
  | some «from» =>
    if «from» != «to»
    then
      let v ← Slice.index_usize messages «from»
      let s := alloc.vec.Vec.deref v
      let i ← slot «from» «to»
      let s1 ← graupel.wire.piece s TAG i
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s1
      ok (cont (iter1, reply1))
    else ok (cont (iter1, reply))

/-- [graupel_reshare::tags_to]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def tags_to_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  (reply : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, reply1) => tags_to_loop.body messages «to» iter1 reply1)
    (iter, reply)

/-- [graupel_reshare::tags_to]:
    Source: 'graupel/reshare/src/lib.rs' -/
def tags_to
  (messages : Slice (alloc.vec.Vec Std.U8)) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len messages
  tags_to_loop { start := 0#usize, «end» := i } messages «to»
    (alloc.vec.Vec.new Std.U8)

/-- [graupel_reshare::column]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.column_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (size : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «from» =>
    let v ← Slice.index_usize messages «from»
    let s := alloc.vec.Vec.deref v
    let s1 ← graupel.wire.piece s size k
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [graupel_reshare::column]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def column_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (size : Std.Usize) (k : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => column_loop.body messages size k iter1 out1)
    (iter, out)

/-- [graupel_reshare::column]:
    Source: 'graupel/reshare/src/lib.rs' -/
def column
  (messages : Slice (alloc.vec.Vec Std.U8)) (size : Std.Usize) (k : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len messages
  column_loop { start := 0#usize, «end» := i } messages size k
    (alloc.vec.Vec.new Std.U8)

/-- [graupel_reshare::column_after]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.column_after_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (first : Std.Usize)
  (size : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «from» =>
    let v ← Slice.index_usize messages «from»
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := first }
    let s1 ← graupel.wire.piece s size k
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [graupel_reshare::column_after]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def column_after_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (first : Std.Usize)
  (size : Std.Usize) (k : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => column_after_loop.body messages first size k iter1
      out1)
    (iter, out)

/-- [graupel_reshare::column_after]:
    Source: 'graupel/reshare/src/lib.rs' -/
def column_after
  (messages : Slice (alloc.vec.Vec Std.U8)) (first : Std.Usize)
  (size : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len messages
  column_after_loop { start := 0#usize, «end» := i } messages first size k
    (alloc.vec.Vec.new Std.U8)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::start]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Coordinator.start_loop.body
  (a : Array Std.U8 64#usize) (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keyed : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keyed)
  | some place =>
    let v2 ←
      Task.keyed
        {
          id := a,
          old := c,
          new := { threshold := i, order := i1, keys := v },
          signers := v1
        } place
    let keyed1 ← alloc.vec.Vec.push keyed v2
    ok (cont (iter1, keyed1))

/-- [graupel_reshare::{graupel_reshare::Coordinator}::start]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Coordinator.start_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : Committee) (i : Std.U8) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U8)
  (keyed : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, keyed1) => Coordinator.start_loop.body a c i i1 v v1 iter1
      keyed1)
    (iter, keyed)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::start]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.start
  (group : graupel.key.GroupKey) (old : Committee) (new : Committee)
  (signers : Slice Std.U8) :
  Result (core.result.Result (Coordinator × (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let bytes ← request group old new signers
  let s := alloc.vec.Vec.deref bytes
  let r ← Task.decode group old new s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val.signers
    let i1 := alloc.vec.Vec.len val.new.keys
    let i2 ← i + i1
    let keyed ←
      Coordinator.start_loop { start := 0#usize, «end» := i2 } val.id 
        val.old val.new.threshold val.new.order val.new.keys val.signers
        (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize))
    let a := Array.repeat 64#usize 0#u8
    let a1 := Array.repeat 64#usize 0#u8
    let i3 := alloc.vec.Vec.len val.signers
    let i4 := alloc.vec.Vec.len val.new.keys
    let i5 ← lift (UScalar.cast .Usize val.new.threshold)
    let gk ← graupel.key.GroupKey.Insts.CoreCloneClone.clone group
    ok (core.result.Result.Ok
      ({
         task := val.id,
         id := a,
         view := a1,
         signers := val.signers,
         old := i3,
         new := i4,
         threshold := i5,
         group := gk,
         keyed
       }, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Coordinator × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      graupel.Abort) residual

/-- [graupel_reshare::{graupel_reshare::Coordinator}::capsules_to]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Coordinator.capsules_to_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (reply : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reply)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v «to»
    let «from» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        k
    let slot1 ← if «from» < i
                then «to» - i
                else slot «from» «to»
    let v2 ← Slice.index_usize messages «from»
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := NONCE }
    let s1 ← graupel.wire.piece s CAPSULE slot1
    let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s1
    ok (cont (iter1, reply1))

/-- [graupel_reshare::{graupel_reshare::Coordinator}::capsules_to]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Coordinator.capsules_to_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  (reply : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, reply1) => Coordinator.capsules_to_loop.body i v messages «to»
      iter1 reply1)
    (iter, reply)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::capsules_to]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.capsules_to
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8))
  (nonces : Slice Std.U8) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let reply ← alloc.slice.Slice.to_vec core.clone.CloneU8 nonces
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.keyed «to»
  let i := alloc.vec.Vec.len v
  Coordinator.capsules_to_loop { start := 0#usize, «end» := i } self.old
    self.keyed messages «to» reply

/-- [graupel_reshare::{graupel_reshare::Coordinator}::greetings]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Coordinator.greetings_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (nonces : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonces)
  | some k =>
    let v ← Slice.index_usize messages k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := NONCE }
    let nonces1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 nonces s
    ok (cont (iter1, nonces1))

/-- [graupel_reshare::{graupel_reshare::Coordinator}::greetings]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Coordinator.greetings_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (nonces : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, nonces1) => Coordinator.greetings_loop0.body messages iter1
      nonces1)
    (iter, nonces)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::greetings]: loop body 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Coordinator.greetings_loop1.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (gk : graupel.key.GroupKey)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) (nonces : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some «to» =>
    let s := alloc.vec.Vec.deref nonces
    let v2 ←
      Coordinator.capsules_to
        {
          task := a,
          id := a1,
          view := a2,
          signers := v,
          old := i,
          new := i1,
          threshold := i2,
          group := gk,
          keyed := v1
        } messages s «to»
    let replies1 ← alloc.vec.Vec.push replies v2
    ok (cont (iter1, replies1))

/-- [graupel_reshare::{graupel_reshare::Coordinator}::greetings]: loop 1:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Coordinator.greetings_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (gk : graupel.key.GroupKey) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) (nonces : alloc.vec.Vec Std.U8)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => Coordinator.greetings_loop1.body a a1 a2 v i i1
      i2 gk v1 messages nonces iter1 replies1)
    (iter, replies)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::greetings]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.greetings
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    graupel.Abort) × Coordinator)
  := do
  let all ← self.old + self.new
  let i ← CAPSULE * self.new
  let from_old ← NONCE + i
  let i1 ← all - 1#usize
  let i2 ← CAPSULE * i1
  let from_new ← NONCE + i2
  let r ← sized messages self.old from_old self.new from_new
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let nonces ←
      Coordinator.greetings_loop0 { start := 0#usize, «end» := all } messages
        (alloc.vec.Vec.new Std.U8)
    let s := alloc.vec.Vec.deref self.signers
    let s1 := alloc.vec.Vec.deref nonces
    let a ← hash.reshare_id self.task s s1
    let replies ←
      Coordinator.greetings_loop1 { start := 0#usize, «end» := all } 
        self.task a self.view self.signers self.old self.new self.threshold
        self.group self.keyed messages nonces (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    ok (core.result.Result.Ok replies, { self with id := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        graupel.Abort) residual
    ok (r1, self)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::joined]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Coordinator.joined_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some «to» =>
    let v ← tags_to messages «to»
    let replies1 ← alloc.vec.Vec.push replies v
    ok (cont (iter1, replies1))

/-- [graupel_reshare::{graupel_reshare::Coordinator}::joined]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Coordinator.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => Coordinator.joined_loop.body messages iter1
      replies1)
    (iter, replies)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::joined]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.joined
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let i ← self.old - 1#usize
  let i1 ← TAG * i
  let i2 ← TAG * self.old
  let r ← sized messages self.old i1 self.new i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let replies ←
      Coordinator.joined_loop { start := 0#usize, «end» := self.old } messages
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok replies)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      graupel.Abort) residual

/-- [graupel_reshare::{graupel_reshare::Coordinator}::dealt]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Coordinator.dealt_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some i2 =>
    let i3 ← i2 - 1#usize
    let reply ← column messages TAG i3
    let reply1 ←
      if i2 >= i1
      then
        do
        let first ← TAG * i
        let i4 ← POINT
        let size ← graupel.sharing.length i4
        let i5 ← i2 - i1
        let v ← column_after messages first size i5
        let s := alloc.vec.Vec.deref v
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
      else ok reply
    let replies1 ← alloc.vec.Vec.push replies reply1
    ok (cont (iter1, replies1))

/-- [graupel_reshare::{graupel_reshare::Coordinator}::dealt]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Coordinator.dealt_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => Coordinator.dealt_loop.body i i1 messages iter1
      replies1)
    (iter, replies)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::dealt]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.dealt
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let i ← self.new - self.threshold
  let far ← i + 1#usize
  let i1 ← TAG * self.new
  let i2 ← POINT
  let i3 ← graupel.sharing.length i2
  let i4 ← far * i3
  let i5 ← i1 + i4
  let r ← sized messages self.old i5 0#usize 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i6 ← self.new + 1#usize
    let replies ←
      Coordinator.dealt_loop { start := 1#usize, «end» := i6 } self.new
        self.threshold messages (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok replies)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      graupel.Abort) residual

/-- [graupel_reshare::{graupel_reshare::Coordinator}::fresh]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.fresh
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) graupel.Abort) ×
    Coordinator)
  := do
  let r ← sized messages 0#usize 0#usize self.new FRESH
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let list ← column messages FRESH 0#usize
    let s := alloc.vec.Vec.deref list
    let a ← hash.reshare_view self.id s
    ok (core.result.Result.Ok list, { self with view := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame graupel.Abort) residual
    ok (r1, self)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::weighed]: loop body 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare.Coordinator.weighed_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some «to» =>
    let v ← tags_to messages «to»
    let replies1 ← alloc.vec.Vec.push replies v
    ok (cont (iter1, replies1))

/-- [graupel_reshare::{graupel_reshare::Coordinator}::weighed]: loop 0:
    Source: 'graupel/reshare/src/lib.rs' -/
@[rust_loop]
def _root_.graupel_reshare.Coordinator.weighed_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => Coordinator.weighed_loop.body messages iter1
      replies1)
    (iter, replies)

/-- [graupel_reshare::{graupel_reshare::Coordinator}::weighed]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.weighed
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  let i ← self.new - 1#usize
  let i1 ← TAG * i
  let r ← sized messages 0#usize 0#usize self.new i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let replies ←
      Coordinator.weighed_loop { start := 0#usize, «end» := self.new } messages
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok replies)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      graupel.Abort) residual

/-- [graupel_reshare::{graupel_reshare::Coordinator}::stored]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.stored
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    graupel.Abort)
  := do
  Coordinator.weighed self messages

/-- [graupel_reshare::{graupel_reshare::Coordinator}::lists]:
    Source: 'graupel/reshare/src/lib.rs' -/
def _root_.graupel_reshare.Coordinator.lists
  (self : Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × graupel.key.GroupKey)
    graupel.Abort)
  := do
  let i ← graupel.sharing.length BLINDS
  let r ← sized messages 0#usize 0#usize self.new i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← graupel.sharing.length BLINDS
    let reply ← column messages i1 0#usize
    let s := alloc.vec.Vec.deref reply
    let a ← new_handle self.view s
    let group ← moved self.group a self.threshold self.new
    ok (core.result.Result.Ok (reply, group))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × graupel.key.GroupKey) (core.convert.FromSame
      graupel.Abort) residual

end graupel_reshare
