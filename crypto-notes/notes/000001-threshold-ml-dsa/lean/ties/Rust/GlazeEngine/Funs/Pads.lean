-- Written by code/translate.sh from the crate glaze-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeEngine.Types
import Rust.GlazeEngine.Ext
import Rust.GlazeEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_engine

variable [X : Ext]

/-- [glaze_engine::pads::by_place]: loop body 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.by_place_loop.body
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (own : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some place1 =>
    if place1 != own
    then
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys
      let i ← moulin_mpc.channel.PAIR_KEY * place1
      let i1 ← place1 + 1#usize
      let i2 ← moulin_mpc.channel.PAIR_KEY * i1
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start := i, «end» := i2 }
      let i3 ← Slice.index_usize set place1
      let a ← Slice.index_usize pairs i3
      let s1 ← lift (Array.to_slice a)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let v1 := index_mut_back s2
      let keys1 := deref_mut_back v1
      ok (cont (iter1, keys1))
    else ok (cont (iter1, keys))

/-- [glaze_engine::pads::by_place]: loop 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.by_place_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (own : Std.Usize) (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => pads.by_place_loop.body pairs set own iter1 keys1)
    (iter, keys)

/-- [glaze_engine::pads::by_place]:
    Source: 'glaze/engine/src/pads.rs' -/
def _root_.glaze_engine.pads.by_place
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (own : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len set
  let i1 ← moulin_mpc.channel.PAIR_KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := Slice.len set
  pads.by_place_loop { start := 0#usize, «end» := i2 } pairs set own keys

/-- [glaze_engine::pads::engine_keys]: loop body 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.engine_keys_loop.body
  (pairs : Slice Std.U8) (own : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some place1 =>
    if place1 != own
    then
      let start ← moulin_mpc.channel.PAIR_KEY * place1
      let i ← place1 + 1#usize
      let «end» ← moulin_mpc.channel.PAIR_KEY * i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) pairs
          { start, «end» }
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
      let d ← glaze.draw.Draw.new (Rust.toStr "glaze/engine-pair") s1
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys
      let (s2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start, «end» }
      let (_, s3) ← glaze.draw.Draw.fill d s2
      let v1 := index_mut_back s3
      let keys1 := deref_mut_back v1
      ok (cont (iter1, keys1))
    else ok (cont (iter1, keys))

/-- [glaze_engine::pads::engine_keys]: loop 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.engine_keys_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice Std.U8)
  (own : Std.Usize) (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => pads.engine_keys_loop.body pairs own iter1 keys1)
    (iter, keys)

/-- [glaze_engine::pads::engine_keys]:
    Source: 'glaze/engine/src/pads.rs' -/
def _root_.glaze_engine.pads.engine_keys
  (pairs : Slice Std.U8) (own : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len pairs
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len pairs
  let i2 ← i1 / moulin_mpc.channel.PAIR_KEY
  pads.engine_keys_loop { start := 0#usize, «end» := i2 } pairs own keys

/-- [glaze_engine::pads::pad_coin]: loop body 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.pad_coin_loop0.body
  (add : Bool) (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (x : Array glaze_proof.field.Fp 23#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array glaze_proof.field.Fp 23#usize)) (glaze.draw.Draw × (Array
    glaze_proof.field.Fp 23#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, x))
  | some v =>
    let i ← glaze.params.P
    let (i1, d1) ← glaze.draw.Draw.below d i
    let y ← glaze_proof.field.Fp.new i1
    let y1 ←
      if add
      then ok y
      else glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg y
    let a ← Array.update x v y1
    ok (cont (iter1, d1, a))

/-- [glaze_engine::pads::pad_coin]: loop 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.pad_coin_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw) (add : Bool)
  (x : Array glaze_proof.field.Fp 23#usize) :
  Result (glaze.draw.Draw × (Array glaze_proof.field.Fp 23#usize))
  := do
  loop
    (fun (iter1, d1, x1) => pads.pad_coin_loop0.body add iter1 d1 x1)
    (iter, d, x)

/-- [glaze_engine::pads::pad_coin]: loop body 1:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.pad_coin_loop1.body
  (x : Array glaze_proof.field.Fp 23#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let (f, index_mut_back) ← Array.index_mut_usize a j
    let i ← 1#usize + j
    let f1 ← Array.index_usize x i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let a1 := index_mut_back f2
    ok (cont (iter1, a1))

/-- [glaze_engine::pads::pad_coin]: loop 1:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.pad_coin_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 4#usize)
  (x : Array glaze_proof.field.Fp 23#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, a1) => pads.pad_coin_loop1.body x iter1 a1)
    (iter, a)

/-- [glaze_engine::pads::pad_coin]: loop body 3:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.pad_coin_loop2_loop0.body
  (x : Array glaze_proof.field.Fp 23#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array glaze_proof.field.Fp 3#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    glaze_proof.field.Fp 3#usize) 5#usize)) (Array (Array glaze_proof.field.Fp
    3#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some v =>
    let (a1, index_mut_back) ← Array.index_mut_usize a v
    let (f, index_mut_back1) ← Array.index_mut_usize a1 c
    let i ← 3#usize * v
    let i1 ← 8#usize + i
    let i2 ← i1 + c
    let f1 ← Array.index_usize x i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let a2 := index_mut_back1 f2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [glaze_engine::pads::pad_coin]: loop 3:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.pad_coin_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array glaze_proof.field.Fp 3#usize) 5#usize)
  (x : Array glaze_proof.field.Fp 23#usize) (c : Std.Usize) :
  Result (Array (Array glaze_proof.field.Fp 3#usize) 5#usize)
  := do
  loop
    (fun (iter1, a1) => pads.pad_coin_loop2_loop0.body x c iter1 a1)
    (iter, a)

/-- [glaze_engine::pads::pad_coin]: loop body 2:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.pad_coin_loop2.body
  (x : Array glaze_proof.field.Fp 23#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 3#usize)
  (a1 : Array (Array glaze_proof.field.Fp 3#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 3#usize) × (Array (Array glaze_proof.field.Fp 3#usize)
    5#usize)) ((Array glaze_proof.field.Fp 3#usize) × (Array (Array
    glaze_proof.field.Fp 3#usize) 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some c =>
    let (f, index_mut_back) ← Array.index_mut_usize a c
    let i ← 5#usize + c
    let f1 ← Array.index_usize x i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let a2 ←
      pads.pad_coin_loop2_loop0 { start := 0#usize, «end» := 5#usize } a1 x c
    let a3 := index_mut_back f2
    ok (cont (iter1, a3, a2))

/-- [glaze_engine::pads::pad_coin]: loop 2:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.pad_coin_loop2
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 3#usize)
  (a1 : Array (Array glaze_proof.field.Fp 3#usize) 5#usize)
  (x : Array glaze_proof.field.Fp 23#usize) :
  Result ((Array glaze_proof.field.Fp 3#usize) × (Array (Array
    glaze_proof.field.Fp 3#usize) 5#usize))
  := do
  loop
    (fun (iter1, a2, a3) => pads.pad_coin_loop2.body x iter1 a2 a3)
    (iter, a, a1)

/-- [glaze_engine::pads::pad_coin]:
    Source: 'glaze/engine/src/pads.rs' -/
def _root_.glaze_engine.pads.pad_coin
  (coin : glaze.session.Coin) (d : glaze.draw.Draw) (add : Bool) :
  Result (glaze.session.Coin × glaze.draw.Draw)
  := do
  let f ← glaze_proof.field.Fp.new 0#u64
  let x := Array.repeat 23#usize f
  let (d1, x1) ←
    pads.pad_coin_loop0 { start := 0#usize, «end» := 23#usize } d add x
  let f1 ← Array.index_usize x1 0#usize
  let f2 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign coin.e f1
  let a ← pads.pad_coin_loop1 { start := 0#usize, «end» := 4#usize } coin.mu x1
  let (a1, a2) ←
    pads.pad_coin_loop2 { start := 0#usize, «end» := 3#usize } coin.key
      coin.macs x1
  ok ({ e := f2, mu := a, key := a1, macs := a2 }, d1)

/-- [glaze_engine::pads::pad_pair]: loop body 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.pad_pair_loop.body
  (me : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coins : Slice glaze.session.Coin) (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze.session.Coin) × glaze.draw.Draw) (Slice glaze.session.Coin))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coins)
  | some k =>
    let (c, index_mut_back) ← Slice.index_mut_usize coins k
    let (c1, d1) ← pads.pad_coin c d (me < other)
    let s := index_mut_back c1
    ok (cont (iter1, s, d1))

/-- [glaze_engine::pads::pad_pair]: loop 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.pad_pair_loop
  (iter : core.ops.range.Range Std.Usize) (coins : Slice glaze.session.Coin)
  (me : Std.Usize) (other : Std.Usize) (d : glaze.draw.Draw) :
  Result (Slice glaze.session.Coin)
  := do
  loop
    (fun (iter1, coins1, d1) => pads.pad_pair_loop.body me other iter1 coins1
      d1)
    (iter, coins, d)

/-- [glaze_engine::pads::pad_pair]:
    Source: 'glaze/engine/src/pads.rs' -/
def _root_.glaze_engine.pads.pad_pair
  (coins : Slice glaze.session.Coin) (key : Slice Std.U8) (me : Std.Usize)
  (other : Std.Usize) (pool1 : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) :
  Result (Slice glaze.session.Coin)
  := do
  let (low, high) ← if me < other
                    then ok (me, other)
                    else ok (other, me)
  let i ← lift (UScalar.cast .U16 low)
  let low1 ← lift (core.num.U16.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U16 high)
  let high1 ← lift (core.num.U16.to_le_bytes i1)
  let s ← lift (Array.to_slice pool1)
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice low1)
  let s3 ← lift (Array.to_slice high1)
  let s4 ← lift (Array.to_slice (Array.make 5#usize [ key, s, s1, s2, s3 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze/pads") s4
  let i2 := Slice.len coins
  pads.pad_pair_loop { start := 0#usize, «end» := i2 } coins me other d

/-- [glaze_engine::pads::pad]: loop body 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.pads.pad_loop.body
  (pairs : Slice Std.U8) (own : Std.Usize) (set : Slice Std.Usize)
  (pool1 : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (coins : Slice glaze.session.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze.session.Coin)) (Slice glaze.session.Coin))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coins)
  | some place1 =>
    if place1 != own
    then
      let i ← moulin_mpc.channel.PAIR_KEY * place1
      let i1 ← place1 + 1#usize
      let i2 ← moulin_mpc.channel.PAIR_KEY * i1
      let key ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) pairs
          { start := i, «end» := i2 }
      let i3 ← Slice.index_usize set own
      let i4 ← Slice.index_usize set place1
      let coins1 ← pads.pad_pair coins key i3 i4 pool1 sid
      ok (cont (iter1, coins1))
    else ok (cont (iter1, coins))

/-- [glaze_engine::pads::pad]: loop 0:
    Source: 'glaze/engine/src/pads.rs' -/
@[rust_loop]
def _root_.glaze_engine.pads.pad_loop
  (iter : core.ops.range.Range Std.Usize) (coins : Slice glaze.session.Coin)
  (pairs : Slice Std.U8) (own : Std.Usize) (set : Slice Std.Usize)
  (pool1 : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (Slice glaze.session.Coin)
  := do
  loop
    (fun (iter1, coins1) => pads.pad_loop.body pairs own set pool1 sid iter1
      coins1)
    (iter, coins)

/-- [glaze_engine::pads::pad]:
    Source: 'glaze/engine/src/pads.rs' -/
def _root_.glaze_engine.pads.pad
  (coins : Slice glaze.session.Coin) (pairs : Slice Std.U8) (own : Std.Usize)
  (set : Slice Std.Usize) (pool1 : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) :
  Result (Slice glaze.session.Coin)
  := do
  let i := Slice.len set
  pads.pad_loop { start := 0#usize, «end» := i } coins pairs own set pool1 sid

end glaze_engine
