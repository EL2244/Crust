-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.LargeEngineKeys.Funs.AllocSrcSlice
import Rust.LargeEngineKeys.Funs.Keys
import Rust.LargeEngineKeys.Funs.ZeroizeSrcLib
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.SliceEnds
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::setup::KEM]
    Source: 'large-engine/src/setup.rs' -/
@[global_simps, irreducible] def _root_.large_engine.setup.KEM : Std.Usize := 1568#usize

/-- [large_engine::setup::ROUNDS]
    Source: 'large-engine/src/setup.rs' -/
@[global_simps, irreducible] def _root_.large_engine.setup.ROUNDS : Std.Usize := 3#usize

/-- [large_engine::setup::relay]: loop body 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.relay_loop0.body
  (terms : points.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let len1 ←
      if round = 1#usize
      then ok len
      else do
           let i1 ← terms.n - 1#usize
           len * i1
    ok (cont (iter1, good && (i = len1)))

/-- [large_engine::setup::relay]: loop 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.relay_loop0
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => setup.relay_loop0.body terms round messages len
      iter1 good1)
    (iter, good)

/-- [large_engine::setup::relay]: loop body 2:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.relay_loop1_loop0.body
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (v : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let «at» ←
      if round = 1#usize
      then ok 0#usize
      else
        do
        let i ← lift (UScalar.cast_fromBool .Usize (v > j))
        let i1 ← v - i
        len * i1
    if round = 1#usize
    then
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) out v
      let v2 ← Slice.index_usize messages j
      let i ← «at» + len
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v2 { start := «at», «end» := i }
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let out1 := index_mut_back v3
      ok (cont (iter1, out1))
    else
      if v != j
      then
        let (v1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) out v
        let v2 ← Slice.index_usize messages j
        let i ← «at» + len
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v2 { start := «at», «end» := i }
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
        let out1 := index_mut_back v3
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [large_engine::setup::relay]: loop 2:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.relay_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => setup.relay_loop1_loop0.body round messages len v
      iter1 out1)
    (iter, out)

/-- [large_engine::setup::relay]: loop body 1:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.relay_loop1.body
  (terms : points.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let out1 ←
      setup.relay_loop1_loop0 { start := 0#usize, «end» := terms.n } round
        messages len out v
    ok (cont (iter1, out1))

/-- [large_engine::setup::relay]: loop 1:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.relay_loop1
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => setup.relay_loop1.body terms round messages len iter1
      out1)
    (iter, out)

/-- [large_engine::setup::relay]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.relay
  (terms : points.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let b ← points.Terms.valid terms
  if b
  then
    let b1 ← points.Terms.whole terms
    if b1
    then
      let i := Slice.len messages
      if i != terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        if round = 0#usize
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          if round > setup.ROUNDS
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let i1 ← round - 1#usize
            let len ←
              Array.index_usize
                (Array.make 3#usize [ 64#usize, setup.KEM, 32#usize ]) i1
            let good ←
              setup.relay_loop0 terms { start := 0#usize, «end» := terms.n }
                round messages len true
            if good
            then
              let i2 ← len * terms.n
              let v := alloc.vec.Vec.with_capacity Std.U8 i2
              let out ←
                alloc.vec.from_elem (core.clone.CloneallocvecVec
                  core.clone.CloneU8) v terms.n
              let out1 ←
                setup.relay_loop1 terms { start := 0#usize, «end» := terms.n }
                  round messages len out
              ok (core.result.Result.Ok out1)
            else ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::setup::STACK]
    Source: 'large-engine/src/setup.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.setup.STACK : Result Std.Usize := 1#usize <<< 13#i32

/-- [large_engine::setup::kem_key]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.kem_key
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  ext.public_key seed

/-- [large_engine::setup::holders]: loop body 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.holders_loop.body
  (kems : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize kems j
    let i := alloc.vec.Vec.len v
    ok (cont (iter1, good && (i = setup.KEM)))

/-- [large_engine::setup::holders]: loop 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.holders_loop
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => setup.holders_loop.body kems iter1 good1)
    (iter, good)

/-- [large_engine::setup::holders]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.holders
  (kems : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := Slice.len kems
  let good ← setup.holders_loop { start := 0#usize, «end» := i } kems true
  if good
  then
    let v ←
      alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
        core.clone.CloneU8 (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8
        Global)) kems
    let s := alloc.vec.Vec.deref v
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← seed_engine.hash.digest (Rust.toStr "large-engine/holders") s1
    ok (some a)
  else ok none

/-- [large_engine::setup::{large_engine::setup::Setup}::new]: loop body 1:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.Setup.new_loop0_loop0.body
  (kems : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some l =>
    let v ← Slice.index_usize kems j
    let v1 ← Slice.index_usize kems l
    let b ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
    ok (cont (iter1, good && b))

/-- [large_engine::setup::{large_engine::setup::Setup}::new]: loop 1:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.Setup.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (good : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => setup.Setup.new_loop0_loop0.body kems j iter1 good1)
    (iter, good)

/-- [large_engine::setup::{large_engine::setup::Setup}::new]: loop body 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.Setup.new_loop0.body
  (kems : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, good))
  | some j =>
    let good1 ←
      setup.Setup.new_loop0_loop0 { start := 0#usize, «end» := j } kems good j
    let v ← Slice.index_usize kems j
    let s := alloc.vec.Vec.deref v
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1, good1))

/-- [large_engine::setup::{large_engine::setup::Setup}::new]: loop 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.Setup.new_loop0
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => setup.Setup.new_loop0.body kems iter1 all1
      good1)
    (iter, all, good)

/-- [large_engine::setup::{large_engine::setup::Setup}::new]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.Setup.new
  (terms : points.Terms) (me : Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (own : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let b ← points.Terms.valid terms
  if b
  then
    let b1 ← points.Terms.whole terms
    if b1
    then
      if me >= terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i := Slice.len kems
        if i != terms.n
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let v ← Slice.index_usize kems me
          let v1 ← setup.kem_key own
          let b2 ←
            alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
          if b2
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let s ← lift (Array.to_slice fresh)
            let b3 ← keys.blank s
            if b3
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              let i1 ← terms.n * setup.KEM
              let all := alloc.vec.Vec.with_capacity Std.U8 i1
              let (all1, good) ←
                setup.Setup.new_loop0 { start := 0#usize, «end» := terms.n }
                  kems all true
              let o ← setup.holders kems
              if good
              then
                match o with
                | none => ok (core.result.Result.Err seed_engine.Abort.Order)
                | some holders =>
                  let s1 ← lift (Array.to_slice fresh)
                  let s2 ← lift (Array.to_slice own)
                  let s3 ←
                    lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
                  let a ←
                    seed_engine.hash.digest (Rust.toStr "large-engine/setup-salt")
                      s3
                  let salt ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a
                  let a1 := Array.repeat 64#usize 0#u8
                  let a2 := Array.repeat 32#usize 0#u8
                  let v2 ←
                    alloc.vec.from_elem (core.clone.CloneArray 32#usize
                      core.clone.CloneU8) a2 terms.n
                  let z ←
                    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) own
                  let z1 ←
                    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) fresh
                  let a3 := Array.repeat 32#usize 0#u8
                  let v3 ←
                    alloc.vec.from_elem (core.clone.CloneArray 32#usize
                      core.clone.CloneU8) a3 terms.n
                  let z2 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (Array.Insts.ZeroizeZeroize 32#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes))) v3
                  let s4 ← lift (Array.to_slice salt)
                  let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
                  ok (core.result.Result.Ok
                    ({
                       keys :=
                         {
                           terms,
                           me,
                           «name» := a1,
                           holders,
                           pairs := v2,
                           groups :=
                             (alloc.vec.Vec.new (Array Std.U8 32#usize))
                         },
                       round := 1#usize,
                       kems := all1,
                       own := z,
                       fresh := z1,
                       salt,
                       held := z2
                     }, v4))
              else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::setup::{large_engine::setup::Setup}::confirm]: loop body 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.Setup.confirm_loop.body
  (me : Std.Usize) («name» : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize)) (ciphertexts : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (formed : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    32#usize))) × Std.Usize × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec (Array
    Std.U8 32#usize)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    32#usize))) × Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, z1, formed, out))
  | some l =>
    let i ← lift (UScalar.cast_fromBool .Usize (l > me))
    let i1 ← l - i
    let «at» ← setup.KEM * i1
    if l != me
    then
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let i2 ← «at» + setup.KEM
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) ciphertexts
          { start := «at», «end» := i2 }
      let o1 ← ext.decapsulate a s
      match o1 with
      | none => ok (cont (iter1, v, z1, formed, out))
      | some theirs =>
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) z1
        let mine ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v1 l
        let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize me l
        let i4 ← lift (UScalar.cast .U8 i3)
        let i5 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize me l
        let i6 ← lift (UScalar.cast .U8 i5)
        let (first, second) ←
          if me < l
          then
            do
            let s1 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) mine ()
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) theirs
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
            ok (s1, s2)
          else
            do
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) theirs
            let s1 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) mine ()
            ok (s1, s2)
        let s1 ← lift (Array.to_slice «name»)
        let s2 ← lift (Array.to_slice (Array.make 2#usize [ i4, i6 ]))
        let s3 ←
          lift (Array.to_slice (Array.make 4#usize [ s1, s2, first, second ]))
        let s4 ← seed_engine.hash.oracle (Rust.toStr "large-engine/setup-pair") s3
        let (a1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v l
        let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
        let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
        let a2 := to_slice_mut_back s6
        let v2 := index_mut_back a2
        let key ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v2 l
        let s7 ← lift (Array.to_slice «name»)
        let i7 ← lift (UScalar.cast .U8 me)
        let i8 ← lift (UScalar.cast .U8 l)
        let s8 ← lift (Array.to_slice (Array.make 2#usize [ i7, i8 ]))
        let s9 ← lift (Array.to_slice (Array.make 2#usize [ s7, s8 ]))
        let a3 ←
          seed_engine.hash.short key (Rust.toStr "large-engine/setup-echo") s9
        let s10 ← lift (Array.to_slice a3)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s10
        let s11 ← lift (Array.to_slice «name»)
        let i9 ← lift (UScalar.cast .U8 l)
        let i10 ← lift (UScalar.cast .U8 me)
        let s12 ← lift (Array.to_slice (Array.make 2#usize [ i9, i10 ]))
        let s13 ← lift (Array.to_slice (Array.make 2#usize [ s11, s12 ]))
        let a4 ←
          seed_engine.hash.short key (Rust.toStr "large-engine/setup-echo") s13
        let (v3, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) z1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v3 l
        let formed1 ← formed + 1#usize
        let v4 := index_mut_back1 a4
        let z2 := deref_mut_back v4
        ok (cont (iter1, v2, z2, formed1, out1))
    else ok (cont (iter1, v, z1, formed, out))

/-- [large_engine::setup::{large_engine::setup::Setup}::confirm]: loop 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.Setup.confirm_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  («name» : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ciphertexts : Slice Std.U8) (formed : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))) × Std.Usize × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, v1, z2, formed1, out1) => setup.Setup.confirm_loop.body me
      «name» z ciphertexts iter1 v1 z2 formed1 out1)
    (iter, v, z1, formed, out)

/-- [large_engine::setup::{large_engine::setup::Setup}::confirm]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.Setup.confirm
  (self : setup.Setup) (ciphertexts : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    setup.Setup)
  := do
  let i := Slice.len ciphertexts
  let i1 ← self.keys.terms.n - 1#usize
  let i2 ← i1 * setup.KEM
  if i != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i3 ← self.keys.terms.n - 1#usize
    let i4 ← 32#usize * i3
    let out := alloc.vec.Vec.with_capacity Std.U8 i4
    let (v, z, formed, out1) ←
      setup.Setup.confirm_loop { start := 0#usize, «end» := self.keys.terms.n }
        self.keys.me self.keys.name self.keys.pairs self.own self.held
        ciphertexts 1#usize out
    let z1 ←
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.own
    if formed = self.keys.terms.n
    then
      ok (core.result.Result.Ok out1,
        { self with keys := { self.keys with pairs := v }, own := z1, held := z
        })
    else
      ok (core.result.Result.Err seed_engine.Abort.Malformed,
        { self with keys := { self.keys with pairs := v }, own := z1, held := z
        })

/-- [large_engine::setup::{large_engine::setup::Setup}::encapsulate]: loop body 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.large_engine.setup.Setup.encapsulate_loop.body
  (me : Std.Usize) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (out : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))) × (alloc.vec.Vec Std.U8) × Bool)
    ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z2, out, good))
  | some l =>
    if l != me
    then
      let a1 := Array.repeat 32#usize 0#u8
      let coins ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
      let i ← lift (UScalar.cast .U8 me)
      let i1 ← lift (UScalar.cast .U8 l)
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z1
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
      let s2 ← lift (Array.to_slice a)
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
      let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
      let s5 ← seed_engine.hash.oracle (Rust.toStr "large-engine/setup-coins") s4
      let (a4, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins
      let (s6, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
      let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
      let i2 ← setup.KEM * l
      let i3 ← l + 1#usize
      let i4 ← setup.KEM * i3
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i2, «end» := i4 }
      let a5 := index_mut_back s7
      let coins1 := deref_mut_back a5
      let a6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins1
      let o1 ← ext.encapsulate s8 a6
      match o1 with
      | none => ok (cont (iter1, z2, out, false))
      | some p =>
        let (ciphertext, secret) := p
        let s9 := alloc.vec.Vec.deref ciphertext
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
        let a7 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) secret
        let (v1, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) z2
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v1 l
        let v2 := index_mut_back1 a7
        let z3 := deref_mut_back1 v2
        ok (cont (iter1, z3, out1, good))
    else ok (cont (iter1, z2, out, good))

/-- [large_engine::setup::{large_engine::setup::Setup}::encapsulate]: loop 0:
    Source: 'large-engine/src/setup.rs' -/
@[rust_loop]
def _root_.large_engine.setup.Setup.encapsulate_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (out : alloc.vec.Vec Std.U8) (good : Bool) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, z3, out1, good1) => setup.Setup.encapsulate_loop.body me a v z
      z1 iter1 z3 out1 good1)
    (iter, z2, out, good)

/-- [large_engine::setup::{large_engine::setup::Setup}::encapsulate]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.Setup.encapsulate
  (self : setup.Setup) (salts : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    setup.Setup)
  := do
  let i := Slice.len salts
  let i1 ← 64#usize * self.keys.terms.n
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i2 ← 64#usize * self.keys.me
    let i3 ← 64#usize * self.keys.me
    let i4 ← i3 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) salts { start := i2, «end» := i4 }
    let b ←
      Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s self.salt
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let v ← points.Terms.encode self.keys.terms
      let s1 := alloc.vec.Vec.deref v
      let s2 := alloc.vec.Vec.deref self.kems
      let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, salts ]))
      let a ← seed_engine.hash.digest (Rust.toStr "large-engine/setup-name") s3
      let i5 ← self.keys.terms.n - 1#usize
      let i6 ← i5 * setup.KEM
      let out := alloc.vec.Vec.with_capacity Std.U8 i6
      let (z, out1, good) ←
        setup.Setup.encapsulate_loop
          { start := 0#usize, «end» := self.keys.terms.n } self.keys.me a
          self.kems self.own self.fresh self.held out true
      let z1 ←
        zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.fresh
      if good
      then
        ok (core.result.Result.Ok out1,
          {
            self
              with
              keys := { self.keys with «name» := a }, fresh := z1, held := z
          })
      else
        ok (core.result.Result.Err seed_engine.Abort.Order,
          {
            self
              with
              keys := { self.keys with «name» := a }, fresh := z1, held := z
          })

/-- [large_engine::setup::{large_engine::setup::Setup}::step]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.Setup.step
  (self : setup.Setup) (reply : Slice Std.U8) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  match self.round.val with
  | 1 =>
    let (r, self1) ← setup.Setup.encapsulate self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | 2 =>
    let (r, self1) ← setup.Setup.confirm self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | _ => ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::setup::{large_engine::setup::Setup}::finish]:
    Source: 'large-engine/src/setup.rs' -/
def _root_.large_engine.setup.Setup.finish
  (self : setup.Setup) (reply : Slice Std.U8) :
  Result (core.result.Result keys.Keys seed_engine.Abort)
  := do
  if self.round != setup.ROUNDS
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i := Slice.len reply
    let i1 ← self.keys.terms.n - 1#usize
    let i2 ← 32#usize * i1
    if i != i2
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.held
      let s := alloc.vec.Vec.deref v
      let all ← core.slice.SliceArray.as_flattened s
      let i3 ← 32#usize * self.keys.me
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) all
          { «end» := i3 }
      let i4 ← 32#usize * self.keys.me
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := i4 }
      let b ← seed_engine.hash.same s1 s2
      let i5 ← self.keys.me + 1#usize
      let i6 ← 32#usize * i5
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) all
          { start := i6 }
      let i7 ← 32#usize * self.keys.me
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := i7 }
      let b1 ← seed_engine.hash.same s3 s4
      if b && b1
      then ok (core.result.Result.Ok self.keys)
      else ok (core.result.Result.Err seed_engine.Abort.Test)

end large_engine
