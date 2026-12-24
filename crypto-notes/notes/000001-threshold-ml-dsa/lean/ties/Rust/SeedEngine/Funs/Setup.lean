-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Ext
import Rust.SeedEngine.Funs.FirmClaims
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.Keys
import Rust.SeedEngine.Funs.Lib
import Rust.SeedEngine.Funs.Sealed
import Rust.SeedEngine.Funs.SealedForm
import Rust.SeedEngine.Funs.SetupSealed
import Rust.SeedEngine.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::setup::salt]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.salt
  (fresh : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a ← hash.digest (Rust.toStr "seed-engine/setup-salt") s1
  ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a

/-- [seed_engine::setup::holders]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.holders_loop.body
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
    let v ← Slice.index_usize kems j
    let i := alloc.vec.Vec.len v
    let v1 ← Slice.index_usize kems j
    let s := alloc.vec.Vec.deref v1
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1, good && (i = ext.KEY_BYTES)))

/-- [seed_engine::setup::holders]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.holders_loop
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => setup.holders_loop.body kems iter1 all1 good1)
    (iter, all, good)

/-- [seed_engine::setup::holders]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.holders
  (kems : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := Slice.len kems
  let (all, good) ←
    setup.holders_loop { start := 0#usize, «end» := i } kems (alloc.vec.Vec.new
      Std.U8) true
  if good
  then
    let s := alloc.vec.Vec.deref all
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← hash.digest (Rust.toStr "seed-engine/holders") s1
    ok (some a)
  else ok none

/-- [seed_engine::setup::named]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.named
  (kems : Slice (alloc.vec.Vec Std.U8)) (digest : Array Std.U8 64#usize) :
  Result Bool
  := do
  let o ← setup.holders kems
  match o with
  | none => ok false
  | some own =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 own digest

/-- [seed_engine::setup::kem_key]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.kem_key
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  ext.kem_key seed

/-- [seed_engine::setup::{seed_engine::setup::Setup}::started]: loop body 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.started_loop0_loop0.body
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

/-- [seed_engine::setup::{seed_engine::setup::Setup}::started]: loop 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.started_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (good : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => setup.Setup.started_loop0_loop0.body kems j iter1
      good1)
    (iter, good)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::started]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.started_loop0.body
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
      setup.Setup.started_loop0_loop0 { start := 0#usize, «end» := j } kems
        good j
    let v ← Slice.index_usize kems j
    let s := alloc.vec.Vec.deref v
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1, good1))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::started]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.started_loop0
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => setup.Setup.started_loop0.body kems iter1 all1
      good1)
    (iter, all, good)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::started]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.started
  (p : (keys.Terms × (Option family.Family))) (me : Std.Usize)
  (kems : Slice (alloc.vec.Vec Std.U8)) (own : Array Std.U8 64#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (terms1, on) := p
  let b ← keys.serves terms1 on
  if b
  then
    if me >= terms1.n
    then ok (core.result.Result.Err Abort.Order)
    else
      let i := Slice.len kems
      if i != terms1.n
      then ok (core.result.Result.Err Abort.Order)
      else
        let v ← Slice.index_usize kems me
        let v1 ← setup.kem_key own
        let b1 ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
        if b1
        then ok (core.result.Result.Err Abort.Order)
        else
          let i1 ← terms1.n * ext.KEY_BYTES
          let all := alloc.vec.Vec.with_capacity Std.U8 i1
          let (all1, good) ←
            setup.Setup.started_loop0 { start := 0#usize, «end» := terms1.n }
              kems all true
          let i2 := alloc.vec.Vec.len all1
          let i3 ← terms1.n * ext.KEY_BYTES
          if good && (i2 = i3)
          then
            let b2 ← setup.named kems terms1.holders
            if b2
            then
              let salt ← setup.salt fresh
              let (sets, crews, tag) ← keys.lists terms1 on me
              let a := Array.repeat 32#usize 0#u8
              let pairs ←
                alloc.vec.from_elem (core.clone.CloneArray 32#usize
                  core.clone.CloneU8) a terms1.n
              let a1 := Array.repeat 32#usize 0#u8
              let i4 := alloc.vec.Vec.len sets
              let seeds ←
                alloc.vec.from_elem (core.clone.CloneArray 32#usize
                  core.clone.CloneU8) a1 i4
              let a2 := Array.repeat 32#usize 0#u8
              let i5 := alloc.vec.Vec.len crews
              let covers ←
                alloc.vec.from_elem (core.clone.CloneArray 32#usize
                  core.clone.CloneU8) a2 i5
              let name1 := Array.repeat 64#usize 0#u8
              let z ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                  own
              let z1 ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                  fresh
              let a3 := Array.repeat 32#usize 0#u8
              let v2 ←
                alloc.vec.from_elem (core.clone.CloneArray 32#usize
                  core.clone.CloneU8) a3 terms1.n
              let z2 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes))) v2
              let s ← lift (Array.to_slice salt)
              let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
              ok (core.result.Result.Ok
                ({
                   keys :=
                     {
                       terms := terms1,
                       me,
                       «name» := name1,
                       pairs,
                       sets,
                       seeds,
                       crews,
                       covers,
                       tag,
                       origin := keys.Origin.Run,
                       salt := name1,
                       «seal» := none
                     },
                   round := 1#usize,
                   kems := all1,
                   own := z,
                   fresh := z1,
                   salt,
                   held := z2,
                   without := 0#u64,
                   sealing := none
                 }, v3))
            else ok (core.result.Result.Err Abort.Order)
          else ok (core.result.Result.Err Abort.Order)
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::setup::sealed::{seed_engine::setup::Setup}::sealed]:
    Source: 'seed-engine/src/setup/sealed.rs' -/
def _root_.seed_engine.setup.sealed.Setup.sealed
  (terms1 : keys.Terms) (me : Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (own : Array Std.U8 64#usize)
  (p : ((Array Std.U8 32#usize) × sealed.Process))
  (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8)) Abort) ×
    sealed.Process)
  := do
  let (lasting, process) := p
  let r ← sealed.filled lasting
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, process1) ← sealed.Process.next process
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue p1 =>
      let (birth, names) := p1
      let a := Array.repeat 64#usize 0#u8
      let drawn ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let number ← lift (core.num.U32.to_le_bytes birth.number)
      let i ← lift (UScalar.cast .U8 me)
      let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      let v ← keys.Terms.encode terms1
      let s1 := alloc.vec.Vec.deref v
      let s2 ← lift (Array.to_slice birth.build)
      let s3 ← lift (Array.to_slice number)
      let s4 ← lift (Array.to_slice fresh)
      let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
      let s6 ← hash.prf lasting (Rust.toStr "seed-engine/sealed-setup") s5
      let (a1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) drawn
      let (s7, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let (_, s8) ← mldsa.keccak.Stream.squeeze s6 s7
      let a2 := index_mut_back s8
      let drawn1 := deref_mut_back a2
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) drawn1
      let r2 ← setup.Setup.started (terms1, none) me kems own a3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (setup1, salt) := val
        let a4 := Array.repeat 64#usize 0#u8
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneArray 64#usize
            core.clone.CloneU8) a4 terms1.n
        let held ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) v1
        let lasting1 ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) lasting
        let names1 ←
          alloc.slice.Slice.to_vec (BuiltinClone ((Array Std.U8 64#usize) ×
            Std.Usize)) names
        let h ← sealed.Hedge.blank terms1.n
        ok (core.result.Result.Ok
          ({
             setup1
               with
               keys := { setup1.keys with «seal» := (some h) },
               sealing :=
                 (some { lasting := lasting1, birth, names := names1, held })
           }, salt), process1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (r3, process1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, process1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, process)

/-- [seed_engine::setup::ROUNDS]
    Source: 'seed-engine/src/setup.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.setup.ROUNDS : Std.Usize := 4#usize

/-- [seed_engine::setup::STACK]
    Source: 'seed-engine/src/setup.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.setup.STACK : Result Std.Usize := 1#usize <<< 13#i32

/-- [seed_engine::setup::makers]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.makers_loop.body
  (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (holders : Array Std.Usize 32#usize) (count : Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    32#usize) × Std.Usize × Std.Usize) ((Array Std.Usize 32#usize) × Std.Usize
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (holders, count, sum))
  | some j =>
    let i ← set >>> j
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then let sum1 ← sum + j
         ok (cont (iter1, holders, count, sum1))
    else
      let a ← Array.update holders count j
      let count1 ← count + 1#usize
      ok (cont (iter1, a, count1, sum))

/-- [seed_engine::setup::makers]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.makers_loop
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32)
  (holders : Array Std.Usize 32#usize) (count : Std.Usize) (sum : Std.Usize) :
  Result ((Array Std.Usize 32#usize) × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, holders1, count1, sum1) => setup.makers_loop.body set iter1
      holders1 count1 sum1)
    (iter, holders, count, sum)

/-- [seed_engine::setup::makers]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.makers
  (n : Std.Usize) (set : Std.U32) : Result (Std.Usize × Std.Usize) := do
  let holders := Array.repeat 32#usize 0#usize
  let (holders1, count, sum) ←
    setup.makers_loop { start := 0#usize, «end» := n } set holders 0#usize
      0#usize
  let i ← sum % count
  let i1 ← Array.index_usize holders1 i
  let i2 ← sum + 1#usize
  let i3 ← i2 % count
  let i4 ← Array.index_usize holders1 i3
  ok (i1, i4)

/-- [seed_engine::setup::sent]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.sent_loop0.body
  (terms1 : keys.Terms) (crews : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) crews
        i
    let i2 ← lift (~~~ i1)
    let i3 ← 1#u32 <<< terms1.n
    let i4 ← i3 - 1#u32
    let i5 ← lift (i2 &&& i4)
    let all1 ← alloc.vec.Vec.push all i5
    ok (cont (iter1, all1))

/-- [seed_engine::setup::sent]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.sent_loop0
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U32) (crews : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => setup.sent_loop0.body terms1 crews iter1 all1)
    (iter, all)

/-- [seed_engine::setup::sent]: loop body 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.sent_loop1_loop0.body
  (terms1 : keys.Terms) (all : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (maker : Std.Usize) (next : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all i
    let i2 ← i1 >>> v
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 0#u32
    then
      if v != maker
      then
        if v != next
        then
          let i4 ← terms1.n * maker
          let i5 ← i4 + v
          let (i6, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) out i5
          let i7 ← i6 + 1#usize
          let out1 := index_mut_back i7
          ok (cont (iter1, out1))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::setup::sent]: loop 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.sent_loop1_loop0
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (maker : Std.Usize) (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => setup.sent_loop1_loop0.body terms1 all i maker next
      iter1 out1)
    (iter, out)

/-- [seed_engine::setup::sent]: loop body 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.sent_loop1.body
  (terms1 : keys.Terms) (all : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all i
    let (maker, next) ← setup.makers terms1.n i1
    let out1 ←
      setup.sent_loop1_loop0 terms1 { start := 0#usize, «end» := terms1.n } all
        out i maker next
    ok (cont (iter1, out1))

/-- [seed_engine::setup::sent]: loop 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.sent_loop1
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => setup.sent_loop1.body terms1 all iter1 out1)
    (iter, out)

/-- [seed_engine::setup::sent]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.sent
  (terms1 : keys.Terms) (on : Option family.Family) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let (all, crews) ←
    match on with
    | none =>
      do
      let v ← keys.sets terms1.n terms1.f 0#u32
      let v1 ← keys.Terms.covers terms1
      ok (v, v1)
    | some family1 =>
      do
      let s ← family.Family.impl.sets family1
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      let v1 ← family.Family.covers family1 terms1
      ok (v, v1)
  let i := alloc.vec.Vec.len crews
  let all1 ← setup.sent_loop0 terms1 { start := 0#usize, «end» := i } all crews
  let i1 ← terms1.n * terms1.n
  let out ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
  let i2 := alloc.vec.Vec.len all1
  setup.sent_loop1 terms1 { start := 0#usize, «end» := i2 } all1 out

/-- [seed_engine::setup::{seed_engine::setup::Setup}::new]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.new
  (terms1 : keys.Terms) (me : Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (own : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s ← lift (Array.to_slice fresh)
  let b ← keys.blank s
  if b
  then ok (core.result.Result.Err Abort.Order)
  else setup.Setup.started (terms1, none) me kems own fresh

/-- [seed_engine::setup::{seed_engine::setup::Setup}::firm]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.firm
  (terms1 : keys.Terms) (me : Std.Usize)
  (p : ((Slice (alloc.vec.Vec Std.U8)) × (Array Std.U8 64#usize)))
  (own : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (kems, claims) := p
  let o ← setup.holders kems
  let r ← core.option.Option.ok_or o Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← firm.claims.holders val claims
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 terms1.holders
        a
    if b
    then ok (core.result.Result.Err Abort.Order)
    else
      let r1 ← setup.Setup.new { terms1 with holders := val } me kems own fresh
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (setup1, salt) := val1
        ok (core.result.Result.Ok
          ({ setup1 with keys := { setup1.keys with terms := terms1 } }, salt))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [seed_engine::setup::{seed_engine::setup::Setup}::beside]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.beside
  (first : keys.Keys) (on : family.Family) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← family.Family.cheaters on
  let i1 ← keys.Keys.cheaters first
  let bound : Bool ←
    if i = i1
    then do
         let s ← lift (Array.to_slice fresh)
         let b ← keys.blank s
         ok (¬ b)
    else ok false
  let bound1 : Bool ←
    if bound
    then do
         let b ← sealed.Keys.sealed first
         ok (¬ b)
    else ok false
  let i2 ← family.Family.impl.signers on
  if i2 = 0#u32
  then ok (core.result.Result.Err Abort.Order)
  else
    let b ← family.Family.fits on first.terms
    if b
    then
      if first.tag.signers != 0#u32
      then ok (core.result.Result.Err Abort.Order)
      else
        if bound1
        then
          let salt ← setup.salt fresh
          let (sets, crews, tag) ← keys.lists first.terms (some on) first.me
          let pairs ←
            alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
              core.clone.CloneU8) first.pairs
          let a := Array.repeat 32#usize 0#u8
          let i3 := alloc.vec.Vec.len sets
          let seeds ←
            alloc.vec.from_elem (core.clone.CloneArray 32#usize
              core.clone.CloneU8) a i3
          let name1 := Array.repeat 64#usize 0#u8
          let s ← lift (Array.to_slice first.name)
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          let a1 := Array.repeat 64#usize 0#u8
          let z ←
            zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
          let a2 := Array.repeat 64#usize 0#u8
          let z1 ←
            zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
          let a3 := Array.repeat 32#usize 0#u8
          let v1 ←
            alloc.vec.from_elem (core.clone.CloneArray 32#usize
              core.clone.CloneU8) a3 first.terms.n
          let z2 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))) v1
          let s1 ← lift (Array.to_slice salt)
          let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          ok (core.result.Result.Ok
            ({
               keys :=
                 {
                   first
                     with
                     «name» := name1,
                     pairs,
                     sets,
                     seeds,
                     crews,
                     covers := (alloc.vec.Vec.new (Array Std.U8 32#usize)),
                     tag,
                     origin := keys.Origin.Run,
                     salt := name1,
                     «seal» := none
                 },
               round := 0#usize,
               kems := v,
               own := z,
               fresh := z1,
               salt,
               held := z2,
               without := 0#u64,
               sealing := none
             }, v2))
        else ok (core.result.Result.Err Abort.Order)
    else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::on]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.on
  (p : (keys.Terms × family.Family)) (me : Std.Usize)
  (kems : Slice (alloc.vec.Vec Std.U8)) (own : Array Std.U8 64#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (terms1, family1) := p
  let i ← family.Family.impl.signers family1
  if i != 0#u32
  then ok (core.result.Result.Err Abort.Order)
  else
    let s ← lift (Array.to_slice fresh)
    let b ← keys.blank s
    if b
    then ok (core.result.Result.Err Abort.Order)
    else setup.Setup.started (terms1, some family1) me kems own fresh

/-- [seed_engine::setup::hidden]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.hidden_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize out i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [seed_engine::setup::hidden]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.hidden_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => setup.hidden_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::setup::hidden]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.hidden
  (x : Slice Std.U8) (pads1 : mldsa.keccak.Stream) :
  Result ((Array Std.U8 32#usize) × mldsa.keccak.Stream)
  := do
  let out := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (pads2, s1) ← mldsa.keccak.Stream.squeeze pads1 s
  let out1 := to_slice_mut_back s1
  let out2 ← setup.hidden_loop { start := 0#usize, «end» := 32#usize } x out1
  ok (out2, pads2)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::pads]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.pads
  (self : setup.Setup) («from» : Std.Usize) («to» : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let i ← «from» + «to»
  let i1 ← i - self.keys.me
  let i2 ← lift (UScalar.cast .U8 «from»)
  let i3 ← lift (UScalar.cast .U8 «to»)
  let s ← lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  keys.Keys.stream self.keys i1 (Rust.toStr "seed-engine/setup-send") s1

/-- [seed_engine::setup::{seed_engine::setup::Setup}::key]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.key
  (self : setup.Setup) (i : Std.Usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize → setup.Setup))
  := do
  let seeds := alloc.vec.Vec.len self.keys.sets
  if i < seeds
  then
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) self.keys.seeds i
    let back :=
      fun a1 =>
        let v := index_mut_back a1
        { self with keys := { self.keys with seeds := v } }
    ok (a, back)
  else
    let i1 ← i - seeds
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) self.keys.covers i1
    let back :=
      fun a1 =>
        let v := index_mut_back a1
        { self with keys := { self.keys with covers := v } }
    ok (a, back)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::lacking]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.lacking
  (self : setup.Setup) (i : Std.Usize) : Result Std.U32 := do
  let seeds := alloc.vec.Vec.len self.keys.sets
  if i < seeds
  then
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.keys.sets i
  else
    let i1 ← i - seeds
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.keys.crews i1
    let i3 ← lift (~~~ i2)
    let i4 ← 1#u32 <<< self.keys.terms.n
    let i5 ← i4 - 1#u32
    ok (i3 &&& i5)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::count]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.count (self : setup.Setup) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.keys.sets
  let i1 := alloc.vec.Vec.len self.keys.crews
  i + i1

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.echo_loop0.body
  (n : Std.Usize) (i : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i1 : Std.Usize) (me : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : keys.Tag) (o : keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge) (i2 : Std.Usize)
  (v5 : alloc.vec.Vec Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (a3 : Array Std.U8 64#usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i3 : Std.U64) (o2 : Option setup.sealed.Sealing)
  (iter : core.ops.range.Range Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    Std.Usize)) × Std.Usize))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done («from», total))
  | some i4 =>
    let i5 ←
      setup.Setup.lacking
        {
          keys :=
            {
              terms := { n, f := i, holders := a, long := l, slots := i1 },
              me,
              «name» := a1,
              pairs := v,
              sets := v1,
              seeds := v2,
              crews := v3,
              covers := v4,
              tag := t,
              origin := o,
              salt := a2,
              «seal» := o1
            },
          round := i2,
          kems := v5,
          own := z,
          fresh := z1,
          salt := a3,
          held := z2,
          without := i3,
          sealing := o2
        } i4
    let (maker, next) ← setup.makers n i5
    if maker != me
    then
      if next != me
      then
        let (v6, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) «from» maker
        let v7 ← alloc.vec.Vec.push v6 i4
        let total1 ← total + 32#usize
        let from1 := index_mut_back v7
        ok (cont (iter1, from1, total1))
      else ok (cont (iter1, «from», total))
    else ok (cont (iter1, «from», total))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.echo_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i1 : Std.Usize) (me : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (i2 : Std.Usize) (v5 : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (a3 : Array Std.U8 64#usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i3 : Std.U64) (o2 : Option setup.sealed.Sealing)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (total : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, from1, total1) => setup.Setup.echo_loop0.body n i a l i1 me a1
      v v1 v2 v3 v4 t o a2 o1 i2 v5 z z1 a3 z2 i3 o2 iter1 from1 total1)
    (iter, «from», total)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop body 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.echo_loop1_loop0.body
  (padded : Slice Std.U8) («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  («at» : Std.Usize) (pads1 : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    Std.Usize × mldsa.keccak.Stream) (setup.Setup × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at»))
  | some i =>
    let i1 ← «at» + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) padded { start := «at», «end» := i1 }
    let (a, pads2) ← setup.hidden s pads1
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) «from» j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (_, key_back) ← setup.Setup.key self i2
    let at1 ← «at» + 32#usize
    let self1 := key_back a
    ok (cont (iter1, self1, at1, pads2))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.echo_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (padded : Slice Std.U8) («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  («at» : Std.Usize) (j : Std.Usize) (pads1 : mldsa.keccak.Stream) :
  Result (setup.Setup × Std.Usize)
  := do
  loop
    (fun (iter1, self1, at1, pads2) => setup.Setup.echo_loop1_loop0.body padded
      «from» j iter1 self1 at1 pads2)
    (iter, self, «at», pads1)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop body 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.echo_loop1.body
  (padded : Slice Std.U8) (me : Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    Std.Usize) setup.Setup)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    if j != me
    then
      let pads1 ← setup.Setup.pads self j me
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) «from» j
      let i := alloc.vec.Vec.len v
      let (self1, at1) ←
        setup.Setup.echo_loop1_loop0 { start := 0#usize, «end» := i } self
          padded «from» «at» j pads1
      ok (cont (iter1, self1, at1))
    else ok (cont (iter1, self, «at»))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.echo_loop1
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (padded : Slice Std.U8) (me : Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) («at» : Std.Usize) :
  Result setup.Setup
  := do
  loop
    (fun (iter1, self1, at1) => setup.Setup.echo_loop1.body padded me «from»
      iter1 self1 at1)
    (iter, self, «at»)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop body 3:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.echo_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))) (setup.Setup ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, hashes))
  | some i =>
    let i1 := alloc.vec.Vec.len self.keys.sets
    let label ←
      if i < i1
      then ok (Rust.toStr "seed-engine/setup-seed")
      else ok (Rust.toStr "seed-engine/cover-seed")
    let i2 ← setup.Setup.lacking self i
    let set ← lift (core.num.U32.to_le_bytes i2)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        hashes
    let (a, key_back) ← setup.Setup.key self i
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice self.keys.name)
    let s2 ← lift (Array.to_slice set)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let a1 ← hash.digest label s3
    let v1 ← alloc.vec.Vec.push v a1
    let hashes1 := deref_mut_back v1
    let self1 := key_back a
    ok (cont (iter1, self1, hashes1))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop 3:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.echo_loop2
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (setup.Setup × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    64#usize))))
  := do
  loop
    (fun (iter1, self1, hashes1) => setup.Setup.echo_loop2.body iter1 self1
      hashes1)
    (iter, self, hashes)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop body 5:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.echo_loop3_loop0.body
  (self : setup.Setup)
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (both : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some i =>
    let i1 ← setup.Setup.lacking self i
    let i2 ← i1 >>> l
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 0#u32
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          hashes
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v i
      let s ← lift (Array.to_slice a)
      let both1 ← mldsa.keccak.Xof.absorb both s
      ok (cont (iter1, both1))
    else ok (cont (iter1, both))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop 5:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.echo_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (l : Std.Usize) (both : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, both1) => setup.Setup.echo_loop3_loop0.body self hashes l
      iter1 both1)
    (iter, both)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop body 4:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.echo_loop3.body
  (me : Std.Usize) (count : Std.Usize)
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    (alloc.vec.Vec Std.U8)) (setup.Setup × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some l =>
    if l != me
    then
      let s ←
        lift (Array.to_slice
          (Array.make 22#usize [
            115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8,
            105#u8, 110#u8, 101#u8, 47#u8, 115#u8, 101#u8, 116#u8, 117#u8,
            112#u8, 45#u8, 98#u8, 111#u8, 116#u8, 104#u8
            ]))
      let both ← mldsa.keccak.Xof.labelled s
      let both1 ←
        setup.Setup.echo_loop3_loop0 { start := 0#usize, «end» := count } self
          hashes l both
      let a ← mldsa.keccak.Xof.digest64 both1
      let both2 ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let i ← lift (UScalar.cast_fromBool .Usize (l > me))
      let i1 ← l - i
      let «at» ← 32#usize * i1
      let i2 ← lift (UScalar.cast .U8 me)
      let i3 ← lift (UScalar.cast .U8 l)
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) both2
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
      let mac ←
        keys.Keys.stream self.keys l (Rust.toStr "seed-engine/setup-echo") s3
      let i4 ← «at» + 32#usize
      let (s4, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) out { start := «at», «end» := i4 }
      let (_, s5) ← mldsa.keccak.Stream.squeeze mac s4
      let i5 ← lift (UScalar.cast .U8 l)
      let i6 ← lift (UScalar.cast .U8 me)
      let s6 ← lift (Array.to_slice (Array.make 2#usize [ i5, i6 ]))
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) both2
      let s7 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let s8 ← lift (Array.to_slice (Array.make 2#usize [ s6, s7 ]))
      let mac1 ←
        keys.Keys.stream self.keys l (Rust.toStr "seed-engine/setup-echo") s8
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.held
      let (a3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v l
      let (s9, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
      let (_, s10) ← mldsa.keccak.Stream.squeeze mac1 s9
      let a4 := to_slice_mut_back s10
      let v1 := index_mut_back1 a4
      let z := deref_mut_back v1
      let a5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) both2
      let self1 ← setup.sealed.Setup.echoes { self with held := z } l a5
      let out1 := index_mut_back s5
      ok (cont (iter1, self1, out1))
    else ok (cont (iter1, self, out))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]: loop 4:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.echo_loop3
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup) (me : Std.Usize)
  (count : Std.Usize)
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (setup.Setup × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1) => setup.Setup.echo_loop3.body me count hashes
      iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::echo]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.echo
  (self : setup.Setup) (padded : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × setup.Setup)
  := do
  let count ← setup.Setup.count self
  let «from» ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
      (alloc.vec.Vec.new Std.Usize) self.keys.terms.n
  let (from1, total) ←
    setup.Setup.echo_loop0 { start := 0#usize, «end» := count }
      self.keys.terms.n self.keys.terms.f self.keys.terms.holders
      self.keys.terms.long self.keys.terms.slots self.keys.me self.keys.name
      self.keys.pairs self.keys.sets self.keys.seeds self.keys.crews
      self.keys.covers self.keys.tag self.keys.origin self.keys.salt
      self.keys.seal self.round self.kems self.own self.fresh self.salt
      self.held self.without self.sealing «from» 0#usize
  let i := Slice.len padded
  if i != total
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let self1 ←
      setup.Setup.echo_loop1 { start := 0#usize, «end» := self.keys.terms.n }
        self padded self.keys.me from1 0#usize
    let v := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) count
    let hashes ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes))) v
    let (self2, hashes1) ←
      setup.Setup.echo_loop2 { start := 0#usize, «end» := count } self1 hashes
    let i1 ← self.keys.terms.n - 1#usize
    let i2 ← 32#usize * i1
    let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let (self3, out1) ←
      setup.Setup.echo_loop3 { start := 0#usize, «end» := self.keys.terms.n }
        self2 self.keys.me count hashes1 out
    ok (core.result.Result.Ok out1, self3)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::seeds]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.seeds_loop0.body
  (n : Std.Usize) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : setup.Setup) (made : alloc.vec.Vec (Std.Usize × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    (alloc.vec.Vec (Std.Usize × Std.U32))) (setup.Setup × (alloc.vec.Vec
    (Std.Usize × Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, made))
  | some i =>
    let set ← setup.Setup.lacking self i
    let i1 ← setup.Setup.lacking self i
    let (maker, next) ← setup.makers n i1
    let (self1, iter2) ←
      if maker = me
      then
        do
        let i2 := alloc.vec.Vec.len self.keys.sets
        let label ←
          if i < i2
          then ok (Rust.toStr "seed-engine/setup-key")
          else ok (Rust.toStr "seed-engine/cover-key")
        let i3 ← maker + next
        let i4 ← i3 - me
        let a ← lift (core.num.U32.to_le_bytes set)
        let s ← lift (Array.to_slice a)
        let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
        let seed ← keys.Keys.stream self.keys i4 label s1
        let (a1, key_back) ← setup.Setup.key self i
        let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
        let (_, s3) ← mldsa.keccak.Stream.squeeze seed s2
        let a2 := to_slice_mut_back s3
        let self2 := key_back a2
        ok (self2, iter1)
      else
        if next = me
        then
          do
          let i2 := alloc.vec.Vec.len self.keys.sets
          let label ←
            if i < i2
            then ok (Rust.toStr "seed-engine/setup-key")
            else ok (Rust.toStr "seed-engine/cover-key")
          let i3 ← maker + next
          let i4 ← i3 - me
          let a ← lift (core.num.U32.to_le_bytes set)
          let s ← lift (Array.to_slice a)
          let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
          let seed ← keys.Keys.stream self.keys i4 label s1
          let (a1, key_back) ← setup.Setup.key self i
          let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
          let (_, s3) ← mldsa.keccak.Stream.squeeze seed s2
          let a2 := to_slice_mut_back s3
          let self2 := key_back a2
          ok (self2, iter1)
        else ok (self, iter1)
    if maker = me
    then
      let i2 ← 1#u32 <<< next
      let i3 ← lift (set ||| i2)
      let made1 ← alloc.vec.Vec.push made (i, i3)
      ok (cont (iter2, self1, made1))
    else ok (cont (iter2, self1, made))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::seeds]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup) (n : Std.Usize)
  (me : Std.Usize) (made : alloc.vec.Vec (Std.Usize × Std.U32)) :
  Result (setup.Setup × (alloc.vec.Vec (Std.Usize × Std.U32)))
  := do
  loop
    (fun (iter1, self1, made1) => setup.Setup.seeds_loop0.body n me iter1 self1
      made1)
    (iter, self, made)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::seeds]: loop body 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.seeds_loop1_loop0.body
  (made : alloc.vec.Vec (Std.Usize × Std.U32)) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (out : alloc.vec.Vec Std.U8) (pads1 : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    (alloc.vec.Vec Std.U8) × mldsa.keccak.Stream) (setup.Setup × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.U32)) made i
    let i2 ← i1 >>> v
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 0#u32
    then
      let (i4, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.U32)) made i
      let (a, key_back) ← setup.Setup.key self i4
      let s ← lift (Array.to_slice a)
      let (a1, pads2) ← setup.hidden s pads1
      let s1 ← lift (Array.to_slice a1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      let self1 := key_back a
      ok (cont (iter1, self1, out1, pads2))
    else ok (cont (iter1, self, out, pads1))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::seeds]: loop 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.seeds_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (made : alloc.vec.Vec (Std.Usize × Std.U32)) (out : alloc.vec.Vec Std.U8)
  (v : Std.Usize) (pads1 : mldsa.keccak.Stream) :
  Result (setup.Setup × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1, pads2) => setup.Setup.seeds_loop1_loop0.body made
      v iter1 self1 out1 pads2)
    (iter, self, out, pads1)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::seeds]: loop body 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.seeds_loop1.body
  (me : Std.Usize) (made : alloc.vec.Vec (Std.Usize × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × setup.Setup))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some v =>
    if v != me
    then
      let pads1 ← setup.Setup.pads self me v
      let i := alloc.vec.Vec.len made
      let (self1, out1) ←
        setup.Setup.seeds_loop1_loop0 { start := 0#usize, «end» := i } self
          made out v pads1
      ok (cont (iter1, self1, out1))
    else ok (cont (iter1, self, out))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::seeds]: loop 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.seeds_loop1
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup) (me : Std.Usize)
  (made : alloc.vec.Vec (Std.Usize × Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × setup.Setup)
  := do
  loop
    (fun (iter1, self1, out1) => setup.Setup.seeds_loop1.body me made iter1
      self1 out1)
    (iter, self, out)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::seeds]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.seeds
  (self : setup.Setup) : Result ((alloc.vec.Vec Std.U8) × setup.Setup) := do
  let i ← setup.Setup.count self
  let (self1, made) ←
    setup.Setup.seeds_loop0 { start := 0#usize, «end» := i } self
      self.keys.terms.n self.keys.me (alloc.vec.Vec.new (Std.Usize × Std.U32))
  let i1 := alloc.vec.Vec.len made
  let i2 ← 32#usize * i1
  let i3 ← i2 * self.keys.terms.n
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  setup.Setup.seeds_loop1 { start := 0#usize, «end» := self.keys.terms.n }
    self1 self.keys.me made out

/-- [seed_engine::setup::{seed_engine::setup::Setup}::make]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.make_loop.body
  (ciphertexts : Slice Std.U8) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (formed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    Std.Usize) (setup.Setup × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, formed))
  | some l =>
    let i ← lift (UScalar.cast_fromBool .Usize (l > me))
    let i1 ← l - i
    let «at» ← ext.CIPHERTEXT_BYTES * i1
    if l != me
    then
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.own
      let i2 ← «at» + ext.CIPHERTEXT_BYTES
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) ciphertexts
          { start := «at», «end» := i2 }
      let o1 ← ext.decapsulate a s
      match o1 with
      | none => ok (cont (iter1, self, formed))
      | some theirs =>
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.held
        let mine ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v l
        let key ←
          if me < l
          then
            do
            let s1 ← lift (Array.to_slice self.keys.name)
            let i3 ← lift (UScalar.cast .U8 me)
            let i4 ← lift (UScalar.cast .U8 l)
            let s2 ← lift (Array.to_slice (Array.make 2#usize [ i3, i4 ]))
            let s3 ← lift (Array.to_slice mine)
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) theirs
            let s4 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
            let s5 ←
              lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
            hash.oracle (Rust.toStr "seed-engine/setup-pair") s5
          else
            do
            let s1 ← lift (Array.to_slice self.keys.name)
            let i3 ← lift (UScalar.cast .U8 l)
            let i4 ← lift (UScalar.cast .U8 me)
            let s2 ← lift (Array.to_slice (Array.make 2#usize [ i3, i4 ]))
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) theirs
            let s3 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
            let s4 ← lift (Array.to_slice mine)
            let s5 ←
              lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
            hash.oracle (Rust.toStr "seed-engine/setup-pair") s5
        let (a1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) self.keys.pairs l
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
        let (_, s2) ← mldsa.keccak.Stream.squeeze key s1
        let a2 := to_slice_mut_back s2
        let v1 := index_mut_back a2
        let i3 ← «at» + ext.CIPHERTEXT_BYTES
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) ciphertexts
            { start := «at», «end» := i3 }
        let a3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) theirs
        let self1 ←
          setup.sealed.Setup.binds
            { self with keys := { self.keys with pairs := v1 } } l s3 a3
        let formed1 ← formed + 1#usize
        ok (cont (iter1, self1, formed1))
    else ok (cont (iter1, self, formed))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::make]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.make_loop
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (ciphertexts : Slice Std.U8) (me : Std.Usize) (formed : Std.Usize) :
  Result (setup.Setup × Std.Usize)
  := do
  loop
    (fun (iter1, self1, formed1) => setup.Setup.make_loop.body ciphertexts me
      iter1 self1 formed1)
    (iter, self, formed)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::make]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.make
  (self : setup.Setup) (ciphertexts : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × setup.Setup)
  := do
  let i := Slice.len ciphertexts
  let i1 ← self.keys.terms.n - 1#usize
  let i2 ← i1 * ext.CIPHERTEXT_BYTES
  if i != i2
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let (self1, formed) ←
      setup.Setup.make_loop { start := 0#usize, «end» := self.keys.terms.n }
        self ciphertexts self.keys.me 1#usize
    let z ←
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self1.own
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self1.held
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
    let s2 ←
      Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s1
    if formed != self.keys.terms.n
    then
      let s3 := as_flattened_mut_back s2
      let v1 := deref_mut_back1 s3
      let z1 := deref_mut_back v1
      ok (core.result.Result.Err Abort.Malformed,
        { self1 with own := z, held := z1 })
    else
      let s3 := as_flattened_mut_back s2
      let v1 := deref_mut_back1 s3
      let z1 := deref_mut_back v1
      let (v2, self2) ← setup.Setup.seeds { self1 with own := z, held := z1 }
      ok (core.result.Result.Ok v2, self2)

/-- [seed_engine::setup::name]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.name
  (terms1 : keys.Terms) (kems : Slice Std.U8) (salts : Slice Std.U8)
  (family1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let v ← keys.Terms.encode terms1
  let s := alloc.vec.Vec.deref v
  let s1 ←
    lift (Array.to_slice (Array.make 4#usize [ s, kems, salts, family1 ]))
  hash.digest (Rust.toStr "seed-engine/setup-name") s1

/-- [seed_engine::setup::{seed_engine::setup::Setup}::named]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.named
  (self : setup.Setup) (salts : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × setup.Setup)
  := do
  let i := Slice.len salts
  let i1 ← 64#usize * self.keys.terms.n
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed, self)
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
    then
      let i5 ← rule.OWN_SALT
      let b1 ← rule.off self.without i5
      if b1
      then
        let s1 := alloc.vec.Vec.deref self.kems
        let s2 := alloc.vec.Vec.deref self.keys.tag.digest
        let a ← setup.name self.keys.terms s1 salts s2
        let (r, self1) ←
          setup.sealed.Setup.rename
            { self with keys := { self.keys with «name» := a } }
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, self1)
      else ok (core.result.Result.Err Abort.Order, self)
    else
      let s1 := alloc.vec.Vec.deref self.kems
      let s2 := alloc.vec.Vec.deref self.keys.tag.digest
      let a ← setup.name self.keys.terms s1 salts s2
      let (r, self1) ←
        setup.sealed.Setup.rename
          { self with keys := { self.keys with «name» := a } }
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self1)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::encapsulate]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.encapsulate_loop.body
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : setup.Setup)
  (out : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Setup ×
    (alloc.vec.Vec Std.U8) × Bool) (setup.Setup × (alloc.vec.Vec Std.U8) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, good))
  | some l =>
    if l != me
    then
      let a := Array.repeat 32#usize 0#u8
      let coins ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let i ← lift (UScalar.cast .U8 me)
      let i1 ← lift (UScalar.cast .U8 l)
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.own
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.fresh
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let s2 ← lift (Array.to_slice self.keys.name)
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
      let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
      let s5 ← hash.oracle (Rust.toStr "seed-engine/setup-coins") s4
      let (a3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins
      let (s6, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
      let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
      let i2 ← ext.KEY_BYTES * l
      let i3 ← l + 1#usize
      let i4 ← ext.KEY_BYTES * i3
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          self.kems { start := i2, «end» := i4 }
      let a4 := index_mut_back s7
      let coins1 := deref_mut_back a4
      let a5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins1
      let o1 ← ext.encapsulate s8 a5
      match o1 with
      | none => ok (cont (iter1, self, out, false))
      | some p =>
        let (ciphertext, secret) := p
        let s9 := alloc.vec.Vec.deref ciphertext
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
        let s10 := alloc.vec.Vec.deref ciphertext
        let self1 ← setup.sealed.Setup.sends self l s10
        let a6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) secret
        let (v, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self1.held
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v l
        let v1 := index_mut_back1 a6
        let z := deref_mut_back1 v1
        ok (cont (iter1, { self1 with held := z }, out1, good))
    else ok (cont (iter1, self, out, good))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::encapsulate]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.encapsulate_loop
  (iter : core.ops.range.Range Std.Usize) (self : setup.Setup) (me : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (setup.Setup × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, self1, out1, good1) => setup.Setup.encapsulate_loop.body me
      iter1 self1 out1 good1)
    (iter, self, out, good)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::encapsulate]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.encapsulate
  (self : setup.Setup) (salts : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × setup.Setup)
  := do
  let (r, self1) ← setup.Setup.named self salts
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← self.keys.terms.n - 1#usize
    let i1 ← i * ext.CIPHERTEXT_BYTES
    let out := alloc.vec.Vec.with_capacity Std.U8 i1
    let (self2, out1, good) ←
      setup.Setup.encapsulate_loop
        { start := 0#usize, «end» := self.keys.terms.n } self1 self.keys.me out
        true
    let z ←
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self2.fresh
    if good
    then ok (core.result.Result.Ok out1, { self2 with fresh := z })
    else ok (core.result.Result.Err Abort.Order, { self2 with fresh := z })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::step]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.step
  (self : setup.Setup) (reply : Slice Std.U8) :
  Result (core.result.Result (setup.Setup × (alloc.vec.Vec Std.U8)) Abort)
  := do
  match self.round.val with
  | 0 =>
    let (r, self1) ← setup.Setup.named self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (out, self2) ← setup.Setup.seeds { self1 with round := 2#usize }
      let s := alloc.vec.Vec.deref out
      ct.open_slice core.marker.CopyU8 s
      let i ← self2.round + 1#usize
      ok (core.result.Result.Ok ({ self2 with round := i }, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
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
        (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | 2 =>
    let (r, self1) ← setup.Setup.make self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | 3 =>
    let (r, self1) ← setup.Setup.echo self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (setup.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | _ => ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::finish]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.Setup.finish_loop.body
  (me : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some l =>
    if l != me
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) want
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          z
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 l
      let s ← lift (Array.to_slice a)
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      let want1 := deref_mut_back v2
      ok (cont (iter1, want1))
    else ok (cont (iter1, want))

/-- [seed_engine::setup::{seed_engine::setup::Setup}::finish]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.Setup.finish_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (want : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, want1) => setup.Setup.finish_loop.body me z iter1 want1)
    (iter, want)

/-- [seed_engine::setup::{seed_engine::setup::Setup}::finish]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.Setup.finish
  (self : setup.Setup) (reply : Slice Std.U8) :
  Result (core.result.Result keys.Keys Abort)
  := do
  if self.round != setup.ROUNDS
  then ok (core.result.Result.Err Abort.Order)
  else
    let i := Slice.len reply
    let i1 ← self.keys.terms.n - 1#usize
    let i2 ← 32#usize * i1
    if i != i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i3 ← 32#usize * self.keys.terms.n
      let v := alloc.vec.Vec.with_capacity Std.U8 i3
      let want ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let want1 ←
        setup.Setup.finish_loop
          { start := 0#usize, «end» := self.keys.terms.n } self.keys.me
          self.held want
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) want1
      let s := alloc.vec.Vec.deref v1
      let b ← hash.same s reply
      if b
      then
        match self.sealing with
        | none => ok (core.result.Result.Ok self.keys)
        | some sealing =>
          let k1 ← setup.sealed.Sealing.close sealing self.keys
          ok (core.result.Result.Ok k1)
      else
        let i4 ← rule.SETUP_ECHO
        let b1 ← rule.off self.without i4
        if b1
        then
          match self.sealing with
          | none => ok (core.result.Result.Ok self.keys)
          | some sealing =>
            let k1 ← setup.sealed.Sealing.close sealing self.keys
            ok (core.result.Result.Ok k1)
        else ok (core.result.Result.Err Abort.Test)

/-- [seed_engine::setup::relayed]: loop body 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.relayed_loop0.body
  (iter : core.ops.range.Range Std.Usize) (parts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        parts i
    let i2 ← i1 * 32#usize
    let parts1 := index_mut_back i2
    ok (cont (iter1, parts1))

/-- [seed_engine::setup::relayed]: loop 0:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.relayed_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, parts1) => setup.relayed_loop0.body iter1 parts1)
    (iter, parts)

/-- [seed_engine::setup::relayed]: loop body 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.relayed_loop1_loop0.body
  (terms1 : keys.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (parts : alloc.vec.Vec Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some v =>
    let i ← terms1.n * j
    let i1 ← i + v
    let len ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        parts i1
    let (out1, iter2) ←
      if round = 1#usize
      then
        do
        let i2 ← «at» + len
        let v1 ← Slice.index_usize messages j
        let i3 := alloc.vec.Vec.len v1
        let v2 ←
          if i2 <= i3
          then
            do
            let (v3, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) out v
            let v4 ← Slice.index_usize messages j
            let i4 ← «at» + len
            let s ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U8) v4 { start := «at», «end» := i4 }
            let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
            ok (index_mut_back v5)
          else ok out
        ok (v2, iter1)
      else
        if v != j
        then
          do
          let i2 ← «at» + len
          let v1 ← Slice.index_usize messages j
          let i3 := alloc.vec.Vec.len v1
          let v2 ←
            if i2 <= i3
            then
              do
              let (v3, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec Std.U8)) out v
              let v4 ← Slice.index_usize messages j
              let i4 ← «at» + len
              let s ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  Std.U8) v4 { start := «at», «end» := i4 }
              let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
              ok (index_mut_back v5)
            else ok out
          ok (v2, iter1)
        else ok (out, iter1)
    if round > 1#usize
    then
      if v != j
      then let at1 ← «at» + len
           ok (cont (iter2, out1, at1))
      else ok (cont (iter2, out1, «at»))
    else ok (cont (iter2, out1, «at»))

/-- [seed_engine::setup::relayed]: loop 2:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.relayed_loop1_loop0
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize)
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => setup.relayed_loop1_loop0.body terms1 round
      messages parts j iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::setup::relayed]: loop body 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.relayed_loop1.body
  (terms1 : keys.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (parts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let (out1, «at») ←
      setup.relayed_loop1_loop0 terms1 { start := 0#usize, «end» := terms1.n }
        round messages parts out j 0#usize
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let at1 ← if round = 1#usize
              then ok 64#usize
              else ok «at»
    ok (cont (iter1, out1, good && (i = at1)))

/-- [seed_engine::setup::relayed]: loop 1:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.relayed_loop1
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize)
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => setup.relayed_loop1.body terms1 round messages
      parts iter1 out1 good1)
    (iter, out, good)

/-- [seed_engine::setup::relayed]: loop body 4:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.relayed_loop2_loop0.body
  (terms1 : keys.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (parts : alloc.vec.Vec Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some v =>
    let i ← terms1.n * j
    let i1 ← i + v
    let len ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        parts i1
    let (out1, iter2) ←
      if round = 1#usize
      then
        do
        let i2 ← «at» + len
        let v1 ← Slice.index_usize messages j
        let i3 := alloc.vec.Vec.len v1
        let v2 ←
          if i2 <= i3
          then
            do
            let (v3, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) out v
            let v4 ← Slice.index_usize messages j
            let i4 ← «at» + len
            let s ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U8) v4 { start := «at», «end» := i4 }
            let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
            ok (index_mut_back v5)
          else ok out
        ok (v2, iter1)
      else
        if v != j
        then
          do
          let i2 ← «at» + len
          let v1 ← Slice.index_usize messages j
          let i3 := alloc.vec.Vec.len v1
          let v2 ←
            if i2 <= i3
            then
              do
              let (v3, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec Std.U8)) out v
              let v4 ← Slice.index_usize messages j
              let i4 ← «at» + len
              let s ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  Std.U8) v4 { start := «at», «end» := i4 }
              let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
              ok (index_mut_back v5)
            else ok out
          ok (v2, iter1)
        else ok (out, iter1)
    if round > 1#usize
    then
      if v != j
      then let at1 ← «at» + len
           ok (cont (iter2, out1, at1))
      else ok (cont (iter2, out1, «at»))
    else ok (cont (iter2, out1, «at»))

/-- [seed_engine::setup::relayed]: loop 4:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.relayed_loop2_loop0
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize)
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => setup.relayed_loop2_loop0.body terms1 round
      messages parts j iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::setup::relayed]: loop body 3:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop_body]
def _root_.seed_engine.setup.relayed_loop2.body
  (terms1 : keys.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (parts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let (out1, «at») ←
      setup.relayed_loop2_loop0 terms1 { start := 0#usize, «end» := terms1.n }
        round messages parts out j 0#usize
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let at1 ← if round = 1#usize
              then ok 64#usize
              else ok «at»
    ok (cont (iter1, out1, good && (i = at1)))

/-- [seed_engine::setup::relayed]: loop 3:
    Source: 'seed-engine/src/setup.rs' -/
@[rust_loop]
def _root_.seed_engine.setup.relayed_loop2
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize)
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => setup.relayed_loop2.body terms1 round messages
      parts iter1 out1 good1)
    (iter, out, good)

/-- [seed_engine::setup::relayed]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.relayed
  (terms1 : keys.Terms) (on : Option family.Family) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← keys.serves terms1 on
  if b
  then
    let i := Slice.len messages
    if i != terms1.n
    then ok (core.result.Result.Err Abort.Order)
    else
      if round = 0#usize
      then ok (core.result.Result.Err Abort.Order)
      else
        if round > setup.ROUNDS
        then ok (core.result.Result.Err Abort.Order)
        else
          let i1 ← round - 1#usize
          let i2 ←
            Array.index_usize
              (Array.make 4#usize [
                64#usize, ext.CIPHERTEXT_BYTES, 0#usize, 32#usize
                ]) i1
          let i3 ← terms1.n * terms1.n
          let parts ← alloc.vec.from_elem core.clone.CloneUsize i2 i3
          if round = 3#usize
          then
            let parts1 ← setup.sent terms1 on
            let i4 ← terms1.n * terms1.n
            let parts2 ←
              setup.relayed_loop0 { start := 0#usize, «end» := i4 } parts1
            let out ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) terms1.n
            let (out1, good) ←
              setup.relayed_loop1 terms1
                { start := 0#usize, «end» := terms1.n } round messages parts2
                out true
            if good
            then ok (core.result.Result.Ok out1)
            else ok (core.result.Result.Err Abort.Malformed)
          else
            let out ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) terms1.n
            let (out1, good) ←
              setup.relayed_loop2 terms1
                { start := 0#usize, «end» := terms1.n } round messages parts
                out true
            if good
            then ok (core.result.Result.Ok out1)
            else ok (core.result.Result.Err Abort.Malformed)
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::setup::relay]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.relay
  (terms1 : keys.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  setup.relayed terms1 none round messages

/-- [seed_engine::setup::relay_on]:
    Source: 'seed-engine/src/setup.rs' -/
def _root_.seed_engine.setup.relay_on
  (p : (keys.Terms × family.Family)) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (terms1, family1) := p
  let i ← family.Family.impl.signers family1
  if i != 0#u32
  then
    if round = 2#usize
    then ok (core.result.Result.Err Abort.Order)
    else setup.relayed terms1 (some family1) round messages
  else setup.relayed terms1 (some family1) round messages

end seed_engine
