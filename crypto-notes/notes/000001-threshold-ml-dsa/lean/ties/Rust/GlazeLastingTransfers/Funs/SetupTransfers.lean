-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingTransfers.Types
import Rust.GlazeLastingTransfers.Funs.SetupLinks
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::setup::transfers::DEPTH]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.transfers.DEPTH : Std.Usize := 8#usize

/-- [glaze_lasting::setup::transfers::TREES]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.transfers.TREES : Result Std.Usize :=
  params.BASE / setup.transfers.DEPTH

/-- [glaze_lasting::setup::transfers::SUMS]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.transfers.SUMS : Std.Usize := 20#usize

/-- [glaze_lasting::setup::transfers::SPENT]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.transfers.SPENT : Result Std.Usize := 8#usize * setup.transfers.SUMS

/-- [glaze_lasting::setup::transfers::WORDS]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.transfers.WORDS : Std.Usize := 12#usize

/-- [glaze_lasting::setup::transfers::WIDE]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.transfers.WIDE : Std.Usize := 5#usize

/-- [glaze_lasting::setup::transfers::SEED]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.transfers.SEED : Std.Usize := 32#usize

/-- [glaze_lasting::setup::transfers::ANSWER]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.transfers.ANSWER : Result Std.Usize := do
  let i ← setup.transfers.TREES
  let i1 ← i + 1#usize
  setup.transfers.SUMS * i1

/-- [glaze_lasting::setup::transfers::WIPE]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.transfers.WIPE : Result Std.Usize := 1#usize <<< 15#i32

/-- [glaze_lasting::setup::transfers::grows]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.grows (a : Std.Usize) (b : Std.Usize) : Result Bool := do
  let i ← lift (a ^^^ b)
  let i1 ← lift (i &&& 1#usize)
  ok ((i1 = 1#usize) = (a > b))

/-- [glaze_lasting::setup::transfers::column_bytes]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.column_bytes
  (run : Std.Usize) (count : Std.Usize) : Result Std.Usize := do
  let i ← if run = 1#usize
          then ok params.BASE
          else ok 0#usize
  let i1 ← count + i
  let i2 ← core.num.Usize.div_ceil i1 8#usize
  let i3 ← setup.transfers.SPENT
  let i4 ← i3 / 8#usize
  i2 + i4

/-- [glaze_lasting::setup::transfers::bytes]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.bytes
  (turn : Std.Usize) (grower : Bool) (count : Std.Usize) :
  Result Std.Usize
  := do
  let i ← turn % 2#usize
  if grower != (i = 1#usize)
  then ok 0#usize
  else
    match turn.val with
    | 0 =>
      let v ← moulin_core.pack.Vector.values params.BASE
      moulin_core.pack.Vector.len v
    | 1 =>
      let i1 ← trees.message_bytes setup.transfers.DEPTH
      let i2 ← setup.transfers.TREES
      let i3 ← i2 * i1
      let i4 ← setup.transfers.TREES
      let i5 ← i4 - 1#usize
      let i6 ← 1#usize / 4#usize
      let i7 ← 1#usize + i6
      let i8 ← setup.transfers.column_bytes i7 count
      let i9 ← i5 * i8
      i3 + i9
    | 4 =>
      let i1 ← trees.message_bytes setup.transfers.DEPTH
      let i2 ← setup.transfers.TREES
      let i3 ← i2 * i1
      let i4 ← setup.transfers.TREES
      let i5 ← i4 - 1#usize
      let i6 ← 4#usize / 4#usize
      let i7 ← 1#usize + i6
      let i8 ← setup.transfers.column_bytes i7 count
      let i9 ← i5 * i8
      i3 + i9
    | 2 => ok setup.transfers.SEED
    | 5 => ok setup.transfers.SEED
    | 3 => setup.transfers.ANSWER
    | 6 => setup.transfers.ANSWER
    | _ => ok 0#usize

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::new]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Run.new
  («name» : Array Std.U8 64#usize) (chooser : Std.Usize) (holder : Std.Usize)
  (run : Std.Usize) (count : Std.Usize) :
  Result setup.transfers.Run
  := do
  let i ← lift (UScalar.cast .U8 run)
  let trees1 ← trees.Names.new «name» chooser holder i
  let i1 ← lift (UScalar.cast .U8 chooser)
  let i2 ← lift (UScalar.cast .U8 holder)
  let i3 ← lift (UScalar.cast .U8 run)
  let s ← lift (Array.to_slice «name»)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ i1, i2, i3 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let leaf ← lanes.Prefix.new (Rust.toStr "glaze-lasting/run-leaf") s2
  let s3 ← lift (Array.to_slice «name»)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ i1, i2, i3 ]))
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ s3, s4 ]))
  let bits ← lanes.Prefix.new (Rust.toStr "glaze-lasting/run-bits") s5
  let s6 ← lift (Array.to_slice «name»)
  let s7 ← lift (Array.to_slice (Array.make 3#usize [ i1, i2, i3 ]))
  let s8 ← lift (Array.to_slice (Array.make 2#usize [ s6, s7 ]))
  let out ← lanes.Prefix.new (Rust.toStr "glaze-lasting/run-out") s8
  let s9 ← lift (Array.to_slice «name»)
  let fields ← alloc.slice.Slice.to_vec core.clone.CloneU8 s9
  let s10 ← lift (Array.to_slice (Array.make 3#usize [ i1, i2, i3 ]))
  let fields1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 fields s10
  let i4 ← setup.transfers.column_bytes run count
  ok { trees := trees1, leaf, bits, out, fields := fields1, size := i4 }

/-- [glaze_lasting::setup::transfers::add_lane]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.add_lane_loop.body
  (sums : Array (Array Std.U64 4#usize) 12#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← x / 8#usize
    let a ← Array.index_usize sums i
    let i1 ← Array.index_usize a l
    let i2 ← x % 8#usize
    let i3 ← 8#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← Slice.index_usize out x
    let i7 ← lift (i6 ^^^ i5)
    let s ← Slice.update out x i7
    ok (cont (iter1, s))

/-- [glaze_lasting::setup::transfers::add_lane]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.add_lane_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  (sums : Array (Array Std.U64 4#usize) 12#usize) (l : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.add_lane_loop.body sums l iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::add_lane]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.add_lane
  (out : Slice Std.U8) (sums : Array (Array Std.U64 4#usize) 12#usize)
  (l : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len out
  setup.transfers.add_lane_loop { start := 0#usize, «end» := i } out sums l

/-- [glaze_lasting::setup::transfers::fold]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.fold_loop0_loop0.body
  (state : Array (Array Std.U64 4#usize) 25#usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 12#usize)) (Array (Array Std.U64 4#usize) 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let a ← Array.index_usize state w
    let i ← Array.index_usize a l
    let a1 ← Array.index_usize sums w
    let i1 ← Array.index_usize a1 l
    let i2 ← lift (i1 ^^^ i)
    let (a2, index_mut_back) ← Array.index_mut_usize sums w
    let a3 ← Array.update a2 l i2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [glaze_lasting::setup::transfers::fold]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.fold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 12#usize)
  (state : Array (Array Std.U64 4#usize) 25#usize) (w : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 12#usize)
  := do
  loop
    (fun (iter1, sums1) => setup.transfers.fold_loop0_loop0.body state w iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting::setup::transfers::fold]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.fold_loop0.body
  (state : Array (Array Std.U64 4#usize) 25#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 12#usize)) (Array (Array Std.U64 4#usize) 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some w =>
    let sums1 ←
      setup.transfers.fold_loop0_loop0
        { start := 0#usize, «end» := lanes.LANES } sums state w
    ok (cont (iter1, sums1))

/-- [glaze_lasting::setup::transfers::fold]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.fold_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 12#usize)
  (state : Array (Array Std.U64 4#usize) 25#usize) :
  Result (Array (Array Std.U64 4#usize) 12#usize)
  := do
  loop
    (fun (iter1, sums1) => setup.transfers.fold_loop0.body state iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::setup::transfers::fold]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[reducible]
def _root_.glaze_lasting.setup.transfers.fold
  (sums : Array (Array Std.U64 4#usize) 12#usize)
  (state : Array (Array Std.U64 4#usize) 25#usize) :
  Result (Array (Array Std.U64 4#usize) 12#usize)
  := do
  setup.transfers.fold_loop0
    { start := 0#usize, «end» := setup.transfers.WORDS } sums state

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop body 2:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0_loop0_loop0.body
  (leaves : Slice Std.U8) (l : Std.Usize) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U64 4#usize) 4#usize))) (zeroize.Zeroizing (Array (Array
    Std.U64 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some w =>
    let i ← 4#usize * y
    let i1 ← i + w
    let i2 ← lanes.word leaves i1
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) seeds
    let (a1, index_mut_back) ← Array.index_mut_usize a w
    let a2 ← Array.update a1 l i2
    let a3 := index_mut_back a2
    let z := deref_mut_back a3
    ok (cont (iter1, z))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop 2:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (leaves : Slice Std.U8)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  (l : Std.Usize) (y : Std.Usize) :
  Result (zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  := do
  loop
    (fun (iter1, seeds1) => setup.transfers.Run.spread_loop0_loop0_loop0.body
      leaves l y iter1 seeds1)
    (iter, seeds)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0_loop0.body
  (tree : Std.Usize) (leaves : Slice Std.U8) (turn : Std.U16)
  (group : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  (heads : zeroize.Zeroizing (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U64 4#usize) 4#usize)) × (zeroize.Zeroizing (Array
    Std.U64 4#usize))) ((zeroize.Zeroizing (Array (Array Std.U64 4#usize)
    4#usize)) × (zeroize.Zeroizing (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seeds, heads))
  | some l =>
    let i ← lanes.LANES * group
    let y ← i + l
    let i1 ← lift (UScalar.cast .U64 tree)
    let i2 ← lift (UScalar.cast .U16 y)
    let i3 ← lift (i2 ^^^ turn)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i4 <<< 16#i32
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) heads
    let i6 ← lift (i1 ||| i5)
    let a1 ← Array.update a l i6
    let seeds1 ←
      setup.transfers.Run.spread_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } leaves seeds l y
    let z := deref_mut_back a1
    ok (cont (iter1, seeds1, z))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (tree : Std.Usize)
  (leaves : Slice Std.U8) (turn : Std.U16)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  (heads : zeroize.Zeroizing (Array Std.U64 4#usize)) (group : Std.Usize) :
  Result ((zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize)) ×
    (zeroize.Zeroizing (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, seeds1, heads1) => setup.transfers.Run.spread_loop0_loop0.body
      tree leaves turn group iter1 seeds1 heads1)
    (iter, seeds, heads)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop body 3:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0_loop1.body
  (four : lanes.Sponges 4#usize) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array (Array Std.U64 4#usize) 12#usize) 9#usize))) ((lanes.Sponges
    4#usize) × (zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize)
    12#usize) 9#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, sums))
  | some i =>
    if i = setup.transfers.DEPTH
    then
      let (a, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 9#usize (Array.Insts.ZeroizeZeroize
          12#usize (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)))) sums
      let (a1, index_mut_back) ← Array.index_mut_usize a i
      let a2 ← setup.transfers.fold a1 four.state
      let a3 := index_mut_back a2
      let z := deref_mut_back a3
      ok (cont (iter1, z))
    else
      let i1 ← lanes.LANES * group
      let i2 ← i1 >>> i
      let i3 ← lift (i2 &&& 1#usize)
      if i3 = 1#usize
      then
        let (a, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Array.Insts.ZeroizeZeroize 9#usize (Array.Insts.ZeroizeZeroize
            12#usize (Array.Insts.ZeroizeZeroize 4#usize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))) sums
        let (a1, index_mut_back) ← Array.index_mut_usize a i
        let a2 ← setup.transfers.fold a1 four.state
        let a3 := index_mut_back a2
        let z := deref_mut_back a3
        ok (cont (iter1, z))
      else ok (cont (iter1, sums))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop 3:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (four : lanes.Sponges 4#usize)
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) (group : Std.Usize) :
  Result ((lanes.Sponges 4#usize) × (zeroize.Zeroizing (Array (Array (Array
    Std.U64 4#usize) 12#usize) 9#usize)))
  := do
  loop
    (fun (iter1, sums1) => setup.transfers.Run.spread_loop0_loop1.body four
      group iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0.body
  (self : setup.transfers.Run) (tree : Std.Usize) (leaves : Slice Std.U8)
  (turn : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (four : lanes.Sponges 4#usize)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  (heads : zeroize.Zeroizing (Array Std.U64 4#usize))
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges
    4#usize) × (zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize)) ×
    (zeroize.Zeroizing (Array Std.U64 4#usize)) × (zeroize.Zeroizing (Array
    (Array (Array Std.U64 4#usize) 12#usize) 9#usize))) (setup.transfers.Run ×
    (zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
    9#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some group =>
    let (seeds1, heads1) ←
      setup.transfers.Run.spread_loop0_loop0
        { start := 0#usize, «end» := lanes.LANES } tree leaves turn seeds heads
        group
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) heads1
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) seeds1
    let four1 ← lanes.Sponges.start four self.leaf a a1
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) seeds1
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64 4#usize)))
        four1.state { «end» := 4#usize }
    let s2 ←
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 4#usize
        core.marker.CopyU64) s s1
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) heads1
    let a4 := to_slice_mut_back s2
    let seeds2 := deref_mut_back a4
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) seeds2
    let four2 ← lanes.Sponges.start four1 self.bits a3 a5
    let i ← core.num.Usize.ilog2 lanes.LANES
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← setup.transfers.DEPTH + 1#usize
    let (four3, sums1) ←
      setup.transfers.Run.spread_loop0_loop1 { start := i1, «end» := i2 } four2
        sums group
    ok (cont (iter1, four3, seeds2, heads1, sums1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.transfers.Run)
  (tree : Std.Usize) (leaves : Slice Std.U8) (turn : Std.U16)
  (four : lanes.Sponges 4#usize)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  (heads : zeroize.Zeroizing (Array Std.U64 4#usize))
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) :
  Result (setup.transfers.Run × (zeroize.Zeroizing (Array (Array (Array Std.U64
    4#usize) 12#usize) 9#usize)))
  := do
  loop
    (fun (iter1, four1, seeds1, heads1, sums1) =>
      setup.transfers.Run.spread_loop0.body self tree leaves turn iter1 four1
      seeds1 heads1 sums1)
    (iter, four, seeds, heads, sums)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop body 5:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop1_loop0.body
  (i : Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (low : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) × Bool)
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if low
    then
      let i2 ← l >>> i1
      let i3 ← lift (i2 &&& 1#usize)
      if i3 = 1#usize
      then
        let (v, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) out
        let i4 ← i1 * i
        let i5 ← i1 + 1#usize
        let i6 ← i5 * i
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v { start := i4, «end» := i6 }
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 9#usize (Array.Insts.ZeroizeZeroize
            12#usize (Array.Insts.ZeroizeZeroize 4#usize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))) sums
        let a1 ← Array.index_usize a setup.transfers.DEPTH
        let s1 ← setup.transfers.add_lane s a1 l
        let v1 := index_mut_back s1
        let out1 := deref_mut_back v1
        ok (cont (iter1, out1, true))
      else ok (cont (iter1, out, true))
    else
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) out
      let i2 ← i1 * i
      let i3 ← i1 + 1#usize
      let i4 ← i3 * i
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start := i2, «end» := i4 }
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 9#usize (Array.Insts.ZeroizeZeroize
          12#usize (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)))) sums
      let a1 ← Array.index_usize a i1
      let s1 ← setup.transfers.add_lane s a1 l
      let v1 := index_mut_back s1
      let out1 := deref_mut_back v1
      ok (cont (iter1, out1, false))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop 5:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (i1 : Std.Usize) (low : Bool) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, low1) => setup.transfers.Run.spread_loop1_loop0.body i
      sums i1 iter1 out1 low1)
    (iter, out, low)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop body 4:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop1.body
  (i : Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← 1#usize <<< i1
    let out1 ←
      setup.transfers.Run.spread_loop1_loop0
        { start := 0#usize, «end» := lanes.LANES } i sums out i1 (i2 <
        lanes.LANES)
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]: loop 4:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.spread_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array (Array Std.U64 4#usize) 12#usize)
  9#usize)) (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => setup.transfers.Run.spread_loop1.body i sums iter1
      out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::spread]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Run.spread
  (self : setup.transfers.Run) (tree : Std.Usize) (leaves : Slice Std.U8)
  (turn : Std.U16) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let four ← lanes.Sponges.empty 4#usize
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 4#usize a
  let seeds ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) a1
  let a2 := Array.repeat 4#usize 0#u64
  let heads ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a2
  let a3 := Array.repeat 4#usize 0#u64
  let a4 := Array.repeat 12#usize a3
  let a5 := Array.repeat 9#usize a4
  let sums ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 9#usize
      (Array.Insts.ZeroizeZeroize 12#usize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))) a5
  let i ← 1#usize <<< setup.transfers.DEPTH
  let i1 ← i / lanes.LANES
  let (self1, sums1) ←
    setup.transfers.Run.spread_loop0 { start := 0#usize, «end» := i1 } self
      tree leaves turn four seeds heads sums
  let i2 ← setup.transfers.DEPTH + 1#usize
  let i3 ← i2 * self1.size
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i4 ← setup.transfers.DEPTH + 1#usize
  setup.transfers.Run.spread_loop1 { start := 0#usize, «end» := i4 } 
    self1.size sums1 out

/-- [glaze_lasting::setup::transfers::read_sums]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.read_sums_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let i7 ← Array.index_usize out i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update out i6 i8
    ok (cont (iter1, a))

/-- [glaze_lasting::setup::transfers::read_sums]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.read_sums_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Array Std.U64 3#usize) :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.read_sums_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::read_sums]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.read_sums
  (b : Slice Std.U8) : Result (Array Std.U64 3#usize) := do
  let out := Array.repeat 3#usize 0#u64
  setup.transfers.read_sums_loop
    { start := 0#usize, «end» := setup.transfers.SUMS } b out

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::weights]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.weights_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : Array Std.U8 20#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array Std.U8 20#usize) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    3#usize)))) (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 3#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) out
    let b1 := to_slice_mut_back s3
    let s4 ← lift (Array.to_slice b1)
    let a ← setup.transfers.read_sums s4
    let v1 ← alloc.vec.Vec.push v a
    let out1 := deref_mut_back v1
    ok (cont (iter1, s2, b1, out1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::weights]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : Array Std.U8 20#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  loop
    (fun (iter1, s1, b1, out1) => setup.transfers.Run.weights_loop0.body iter1
      s1 b1 out1)
    (iter, s, b, out)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::weights]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.weights_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U64 3#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U64 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let unit := Array.repeat 3#usize 0#u64
    let i ← m % 64#usize
    let i1 ← m / 64#usize
    let i2 ← 1#u64 <<< i
    let unit1 ← Array.update unit i1 i2
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 3#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) out
    let v1 ← alloc.vec.Vec.push v unit1
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::weights]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.weights_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  loop
    (fun (iter1, out1) => setup.transfers.Run.weights_loop1.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::weights]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Run.weights
  (self : setup.transfers.Run) (seed : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 25#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 114#u8, 117#u8, 110#u8, 45#u8,
        119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 := alloc.vec.Vec.deref self.fields
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let x2 ← mldsa.keccak.Xof.absorb_string x1 seed
  let s2 ← mldsa.keccak.Xof.finish x2
  let b := Array.repeat 20#usize 0#u8
  let i ← 8#usize * self.size
  let v := alloc.vec.Vec.with_capacity (Array Std.U64 3#usize) i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← 8#usize * self.size
  let i2 ← setup.transfers.SPENT
  let i3 ← i1 - i2
  let out1 ←
    setup.transfers.Run.weights_loop0 { start := 0#usize, «end» := i3 } s2 b
      out
  let i4 ← setup.transfers.SPENT
  setup.transfers.Run.weights_loop1 { start := 0#usize, «end» := i4 } out1

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::string]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.string_loop0.body
  (self : setup.transfers.Run) (columns1 : Slice Std.U8) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (setup.transfers.Run × (zeroize.Zeroizing (Array
    Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, row))
  | some c =>
    let i ← c * self.size
    let i1 ← j / 8#usize
    let i2 ← i + i1
    let i3 ← Slice.index_usize columns1 i2
    let i4 ← j % 8#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u8)
    let i7 ← c % setup.transfers.DEPTH
    let i8 ← i6 <<< i7
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) row
    let i9 ← c / setup.transfers.DEPTH
    let i10 ← Array.index_usize a i9
    let i11 ← lift (i10 ||| i8)
    let a1 ← Array.update a i9 i11
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::string]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.string_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.transfers.Run)
  (columns1 : Slice Std.U8) (j : Std.Usize)
  (row : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (setup.transfers.Run × (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, row1) => setup.transfers.Run.string_loop0.body self columns1 j
      iter1 row1)
    (iter, row)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::string]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Run.string_loop1.body
  (shift : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (row : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some b =>
    let i ← Slice.index_usize shift b
    let i1 ← lift (UScalar.cast .U8 i)
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) row
    let i2 ← Array.index_usize a b
    let i3 ← lift (i2 ^^^ i1)
    let a1 ← Array.update a b i3
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::string]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Run.string_loop1
  (iter : core.ops.range.Range Std.Usize) (shift : Slice Std.U16)
  (row : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, row1) => setup.transfers.Run.string_loop1.body shift iter1
      row1)
    (iter, row)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Run}::string]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Run.string
  (self : setup.transfers.Run) (columns1 : Slice Std.U8) (j : Std.Usize)
  (shift : Slice Std.U16) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let a := Array.repeat 32#usize 0#u8
  let row ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← setup.transfers.TREES
  let i1 ← i * setup.transfers.DEPTH
  let (self1, row1) ←
    setup.transfers.Run.string_loop0 { start := 0#usize, «end» := i1 } self
      columns1 j row
  let i2 := Slice.len shift
  let row2 ←
    setup.transfers.Run.string_loop1 { start := 0#usize, «end» := i2 } shift
      row1
  let i3 ← lift (UScalar.cast .U64 j)
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) row2
  lanes.Prefix.squeeze self1.out i3 a1 out

/-- [glaze_lasting::setup::transfers::add]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.add_loop.body
  (b : Slice Std.U8) (mask : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (i1 &&& mask)
    let i3 ← Slice.index_usize a i
    let i4 ← lift (i3 ^^^ i2)
    let s ← Slice.update a i i4
    ok (cont (iter1, s))

/-- [glaze_lasting::setup::transfers::add]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.add_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (mask : Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, a1) => setup.transfers.add_loop.body b mask iter1 a1)
    (iter, a)

/-- [glaze_lasting::setup::transfers::add]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.add
  (a : Slice Std.U8) (b : Slice Std.U8) (mask : Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len a
  setup.transfers.add_loop { start := 0#usize, «end» := i } a b mask

/-- [glaze_lasting::setup::transfers::write_sums]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.write_sums_loop.body
  (x : Array Std.U64 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Array.index_usize x i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::transfers::write_sums]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.write_sums_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 3#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.write_sums_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::write_sums]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[reducible]
def _root_.glaze_lasting.setup.transfers.write_sums
  (x : Array Std.U64 3#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  setup.transfers.write_sums_loop
    { start := 0#usize, «end» := setup.transfers.SUMS } x out

/-- [glaze_lasting::setup::transfers::bit_mask]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.bit_mask
  (x : Std.U64) (i : Std.Usize) : Result Std.U64 := do
  let i1 ← x >>> i
  let i2 ← lift (i1 &&& 1#u64)
  let i3 ← core.num.U64.wrapping_neg i2
  core.hint.black_box i3

/-- [glaze_lasting::setup::transfers::weigh]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.weigh_loop0_loop0.body
  (weights : Slice (Array Std.U64 3#usize)) (j : Std.Usize) (mask : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let a ← Slice.index_usize weights j
    let i ← Array.index_usize a w
    let i1 ← lift (i &&& mask)
    let i2 ← Array.index_usize out w
    let i3 ← lift (i2 ^^^ i1)
    let a1 ← Array.update out w i3
    ok (cont (iter1, a1))

/-- [glaze_lasting::setup::transfers::weigh]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.U64 3#usize)) (out : Array Std.U64 3#usize)
  (j : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.weigh_loop0_loop0.body weights j mask
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::weigh]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.weigh_loop0.body
  (column : Slice Std.U8) (weights : Slice (Array Std.U64 3#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j / 8#usize
    let i1 ← Slice.index_usize column i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← j % 8#usize
    let mask ← setup.transfers.bit_mask i2 i3
    let out1 ←
      setup.transfers.weigh_loop0_loop0 { start := 0#usize, «end» := 3#usize }
        weights out j mask
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::transfers::weigh]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (column : Slice Std.U8)
  (weights : Slice (Array Std.U64 3#usize)) (out : Array Std.U64 3#usize) :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.weigh_loop0.body column weights iter1
      out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::weigh]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.weigh
  (column : Slice Std.U8) (weights : Slice (Array Std.U64 3#usize)) :
  Result (Array Std.U64 3#usize)
  := do
  let out := Array.repeat 3#usize 0#u64
  let i := Slice.len weights
  setup.transfers.weigh_loop0 { start := 0#usize, «end» := i } column weights
    out

/-- [glaze_lasting::setup::transfers::weigh_bytes::LOW]
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.transfers.weigh_bytes.LOW : Std.U64 := 72340172838076673#u64

/-- [glaze_lasting::setup::transfers::weigh_bytes]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.weigh_bytes_loop0_loop0.body
  (more : Array Std.U64 3#usize) (mask : Std.U64)
  (bits : Array Std.U64 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Array.index_usize out w
    let i1 ← 127#u64 * setup.transfers.weigh_bytes.LOW
    let i2 ← lift (i &&& i1)
    let i3 ← i2 <<< 1#i32
    let i4 ← Array.index_usize out w
    let i5 ← i4 >>> 7#i32
    let i6 ← lift (i5 &&& setup.transfers.weigh_bytes.LOW)
    let i7 ← lift (core.num.U64.wrapping_mul i6 27#u64)
    let times_x ← lift (i3 ^^^ i7)
    let i8 ← Array.index_usize bits w
    let i9 ← lift (times_x ^^^ i8)
    let i10 ← Array.index_usize more w
    let i11 ← lift (i10 &&& mask)
    let i12 ← lift (i9 ^^^ i11)
    let a ← Array.update out w i12
    ok (cont (iter1, a))

/-- [glaze_lasting::setup::transfers::weigh_bytes]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.weigh_bytes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (more : Array Std.U64 3#usize)
  (out : Array Std.U64 3#usize) (mask : Std.U64) (bits : Array Std.U64 3#usize)
  :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.weigh_bytes_loop0_loop0.body more
      mask bits iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::weigh_bytes]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.weigh_bytes_loop0.body
  (run : setup.transfers.Run) (columns1 : Slice Std.U8) (b : Std.Usize)
  (weights : Slice (Array Std.U64 3#usize)) (digit : Std.U16)
  (more : Array Std.U64 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← setup.transfers.DEPTH - 1#usize
    let i1 ← i - k
    let i2 ← setup.transfers.DEPTH * b
    let i3 ← i2 + i1
    let «at» ← i3 * run.size
    let i4 ← lift (UScalar.cast .U64 digit)
    let mask ← setup.transfers.bit_mask i4 i1
    let i5 ← «at» + run.size
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) columns1 { start := «at», «end» := i5 }
    let bits ← setup.transfers.weigh s weights
    let out1 ←
      setup.transfers.weigh_bytes_loop0_loop0
        { start := 0#usize, «end» := 3#usize } more out mask bits
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::transfers::weigh_bytes]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.weigh_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (run : setup.transfers.Run)
  (columns1 : Slice Std.U8) (b : Std.Usize)
  (weights : Slice (Array Std.U64 3#usize)) (digit : Std.U16)
  (more : Array Std.U64 3#usize) (out : Array Std.U64 3#usize) :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.weigh_bytes_loop0.body run columns1 b
      weights digit more iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::weigh_bytes]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.weigh_bytes
  (run : setup.transfers.Run) (columns1 : Slice Std.U8) (b : Std.Usize)
  (weights : Slice (Array Std.U64 3#usize)) (digit : Std.U16)
  (more : Array Std.U64 3#usize) :
  Result (Array Std.U64 3#usize)
  := do
  let out := Array.repeat 3#usize 0#u64
  setup.transfers.weigh_bytes_loop0
    { start := 0#usize, «end» := setup.transfers.DEPTH } run columns1 b weights
    digit more out

/-- [glaze_lasting::setup::transfers::nodes]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.nodes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 32#usize * i
    let i2 ← i + 1#usize
    let i3 ← 32#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v1 := index_mut_back a1
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::transfers::nodes]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.nodes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, out1) => setup.transfers.nodes_loop.body bytes iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::nodes]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.nodes
  (bytes : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let i := Slice.len bytes
  let i1 ← i / 32#usize
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) out
  let i2 := alloc.vec.Vec.len v1
  setup.transfers.nodes_loop { start := 0#usize, «end» := i2 } bytes out

/-- [glaze_lasting::setup::transfers::twins]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.twins_loop.body
  (strings1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U8 32#usize)
  2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array (Array Std.U8 32#usize) 2#usize))))
    (zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U8 32#usize)
    2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) out
    let i1 ← i / 2#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.U8 32#usize) 2#usize)) v i1
    let i2 ← i % 2#usize
    let (a1, index_mut_back1) ← Array.index_mut_usize a i2
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let i3 ← 32#usize * i
    let i4 ← i + 1#usize
    let i5 ← 32#usize * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) strings1 { start := i3, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a2 := to_slice_mut_back s2
    let a3 := index_mut_back1 a2
    let v1 := index_mut_back a3
    let z := deref_mut_back v1
    ok (cont (iter1, z))

/-- [glaze_lasting::setup::transfers::twins]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.twins_loop
  (iter : core.ops.range.Range Std.Usize) (strings1 : Slice Std.U8)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U8 32#usize)
  2#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U8 32#usize)
    2#usize)))
  := do
  loop
    (fun (iter1, out1) => setup.transfers.twins_loop.body strings1 iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::twins]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.twins
  (strings1 : Slice Std.U8) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U8 32#usize)
    2#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 2#usize a
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize (core.clone.CloneArray
      32#usize core.clone.CloneU8)) a1 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))) v
  let i ← 2#usize * count
  setup.transfers.twins_loop { start := 0#usize, «end» := i } strings1 out

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::grow]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Chooser.grow_loop.body
  (n : trees.Names) (p : lanes.Prefix) (p1 : lanes.Prefix) (p2 : lanes.Prefix)
  (v : alloc.vec.Vec Std.U8) (size : Std.Usize)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (columns1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (choices : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec Std.U8)
    × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, columns1, choices))
  | some b =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        roots
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 b
    let s ← trees.leaves n setup.transfers.DEPTH b a
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v2
    let nine ←
      setup.transfers.Run.spread
        { trees := n, leaf := p, bits := p1, out := p2, fields := v, size } b
        s1 0#u16
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) columns1
    let i ← setup.transfers.DEPTH * b
    let i1 ← i * size
    let i2 ← b + 1#usize
    let i3 ← setup.transfers.DEPTH * i2
    let i4 ← i3 * size
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v3 { start := i1, «end» := i4 }
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) nine
    let i5 ← setup.transfers.DEPTH * size
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v4 { «end» := i5 }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
    if b = 0#usize
    then
      let (v5, deref_mut_back1) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) choices
      let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v5)
      let v6 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) nine
      let i6 ← setup.transfers.DEPTH * size
      let s6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v6 { start := i6 }
      let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
      let v7 := deref_mut_back2 s7
      let choices1 := deref_mut_back1 v7
      let v8 := index_mut_back s4
      let columns2 := deref_mut_back v8
      ok (cont (iter1, out, columns2, choices1))
    else
      let (v5, deref_mut_back1) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) nine
      let i6 ← setup.transfers.DEPTH * size
      let (s5, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v5 { start := i6 }
      let v6 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) choices
      let s6 := alloc.vec.Vec.deref v6
      let s7 ← setup.transfers.add s5 s6 255#u8
      let v7 := index_mut_back1 s7
      let nine1 := deref_mut_back1 v7
      let v8 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) nine1
      let i7 ← setup.transfers.DEPTH * size
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v8 { start := i7 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
      let v9 := index_mut_back s4
      let columns2 := deref_mut_back v9
      ok (cont (iter1, out1, columns2, choices))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::grow]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Chooser.grow_loop
  (iter : core.ops.range.Range Std.Usize) (n : trees.Names) (p : lanes.Prefix)
  (p1 : lanes.Prefix) (p2 : lanes.Prefix) (v : alloc.vec.Vec Std.U8)
  (size : Std.Usize)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (out : alloc.vec.Vec Std.U8)
  (columns1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (choices : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U8)) × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1, columns2, choices1) =>
      setup.transfers.Chooser.grow_loop.body n p p1 p2 v size roots iter1 out1
      columns2 choices1)
    (iter, out, columns1, choices)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::grow]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Chooser.grow
  (run : setup.transfers.Run) (roots : Slice Std.U8) (strings1 : Slice Std.U8)
  :
  Result (setup.transfers.Chooser × (alloc.vec.Vec Std.U8))
  := do
  let roots1 ← setup.transfers.nodes roots
  let pairs1 ← setup.transfers.twins strings1 params.BASE
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) roots1
  let s := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)))) pairs1
  let s1 := alloc.vec.Vec.deref v1
  let grown ← trees.grow run.trees setup.transfers.DEPTH s s1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) grown
  let i := alloc.vec.Vec.len v2
  let i1 ← setup.transfers.TREES
  let i2 ← i1 - 1#usize
  let i3 ← i2 * run.size
  let i4 ← i + i3
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) grown
  let s2 := alloc.vec.Vec.deref v3
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
  let i5 ← params.BASE * run.size
  let v4 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i5
  let columns1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v4
  let v5 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 run.size
  let choices ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v5
  let i6 ← setup.transfers.TREES
  let (out2, columns2, choices1) ←
    setup.transfers.Chooser.grow_loop { start := 0#usize, «end» := i6 }
      run.trees run.leaf run.bits run.out run.fields run.size roots1 out1
      columns1 choices
  ok ({ run, choices := choices1, columns := columns2 }, out2)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::answer]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Chooser.answer_loop0.body
  (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (weights : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 3#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) weights
    let s2 := alloc.vec.Vec.deref v1
    let a := Array.repeat 3#usize 0#u64
    let a1 ← setup.transfers.weigh_bytes r s1 b s2 0#u16 a
    let out1 ← setup.transfers.write_sums a1 out
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::answer]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Chooser.answer_loop0
  (iter : core.ops.range.Range Std.Usize) (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (weights : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => setup.transfers.Chooser.answer_loop0.body r s weights
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::answer]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Chooser.answer_loop1.body
  (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (choices : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (strings1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (choices, strings1))
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let i ← j / 8#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← j % 8#usize
    let i3 ← i1 >>> i2
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) choices
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        j
    let i4 ← lift (i3 &&& 1#u8)
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← lift (Array.to_slice (Std.Array.empty Std.U16))
    let (v3, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) strings1
    let i5 ← 32#usize * j
    let i6 ← j + 1#usize
    let i7 ← 32#usize * i6
    let (s4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v3 { start := i5, «end» := i7 }
    let s5 ← setup.transfers.Run.string r s2 j s3 s4
    let v4 := index_mut_back1 s5
    let strings2 := deref_mut_back1 v4
    let v5 := index_mut_back i4
    let choices1 := deref_mut_back v5
    ok (cont (iter1, choices1, strings2))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::answer]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Chooser.answer_loop1
  (iter : core.ops.range.Range Std.Usize) (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (choices : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (strings1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, choices1, strings2) =>
      setup.transfers.Chooser.answer_loop1.body r s s1 iter1 choices1 strings2)
    (iter, choices, strings1)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Chooser}::answer]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Chooser.answer
  (self : setup.transfers.Chooser) (seed : Slice Std.U8) (count : Std.Usize) :
  Result (((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec
    Std.U8))
  := do
  let weights ← setup.transfers.Run.weights self.run seed
  let i ← setup.transfers.ANSWER
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.choices
  let s := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) weights
  let s1 := alloc.vec.Vec.deref v1
  let a ← setup.transfers.weigh s s1
  let out1 ← setup.transfers.write_sums a out
  let i1 ← setup.transfers.TREES
  let out2 ←
    setup.transfers.Chooser.answer_loop0 { start := 0#usize, «end» := i1 }
      self.run self.columns weights out1
  let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 count
  let choices ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v2
  let i2 ← 32#usize * count
  let v3 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let strings1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let (choices1, strings2) ←
    setup.transfers.Chooser.answer_loop1 { start := 0#usize, «end» := count }
      self.run self.choices self.columns choices strings1
  ok ((choices1, strings2), out2)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::take]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Holder.take_loop0_loop0.body
  (size : Std.Usize) (message : Slice Std.U8) (cut : Std.Usize) (b : Std.Usize)
  (digit : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (nine : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nine)
  | some i =>
    let i1 ← b - 1#usize
    let i2 ← i1 * size
    let i3 ← cut + i2
    let i4 ← b * size
    let i5 ← cut + i4
    let correction ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i3, «end» := i5 }
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) nine
    let i6 ← i * size
    let i7 ← i + 1#usize
    let i8 ← i7 * size
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i6, «end» := i8 }
    let i9 ← lift (UScalar.cast .U64 digit)
    let i10 ← setup.transfers.bit_mask i9 i
    let i11 ← lift (UScalar.cast .U8 i10)
    let s1 ← setup.transfers.add s correction i11
    let v1 := index_mut_back s1
    let nine1 := deref_mut_back v1
    ok (cont (iter1, nine1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::take]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Holder.take_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (message : Slice Std.U8) (cut : Std.Usize) (b : Std.Usize) (digit : Std.U16)
  (nine : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, nine1) => setup.transfers.Holder.take_loop0_loop0.body size
      message cut b digit iter1 nine1)
    (iter, nine)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::take]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Holder.take_loop0.body
  (n : trees.Names) (p : lanes.Prefix) (p1 : lanes.Prefix) (p2 : lanes.Prefix)
  (v : alloc.vec.Vec Std.U8) (size : Std.Usize) (message : Slice Std.U8)
  (cut : Std.Usize) (held : trees.Punctured)
  (iter : core.ops.range.Range Std.Usize)
  (columns1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) (trees.Punctured ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, columns1))
  | some b =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) held.digits
    let digit ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1 b
    let s ← trees.turned_leaves n setup.transfers.DEPTH b held
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v2
    let nine ←
      setup.transfers.Run.spread
        { trees := n, leaf := p, bits := p1, out := p2, fields := v, size } b
        s1 digit
    let i ← if b = 0#usize
            then ok 0#usize
            else ok setup.transfers.DEPTH
    let nine1 ←
      setup.transfers.Holder.take_loop0_loop0 { start := 0#usize, «end» := i }
        size message cut b digit nine
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) columns1
    let i1 ← setup.transfers.DEPTH * b
    let i2 ← i1 * size
    let i3 ← b + 1#usize
    let i4 ← setup.transfers.DEPTH * i3
    let i5 ← i4 * size
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v3 { start := i2, «end» := i5 }
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) nine1
    let i6 ← setup.transfers.DEPTH * size
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v4 { «end» := i6 }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
    let v5 := index_mut_back s4
    let columns2 := deref_mut_back v5
    ok (cont (iter1, columns2))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::take]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Holder.take_loop0
  (iter : core.ops.range.Range Std.Usize) (n : trees.Names) (p : lanes.Prefix)
  (p1 : lanes.Prefix) (p2 : lanes.Prefix) (v : alloc.vec.Vec Std.U8)
  (size : Std.Usize) (message : Slice Std.U8) (cut : Std.Usize)
  (held : trees.Punctured)
  (columns1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (trees.Punctured × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, columns2) => setup.transfers.Holder.take_loop0.body n p p1 p2
      v size message cut held iter1 columns2)
    (iter, columns1)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::take]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Holder.take
  (run : setup.transfers.Run) (message : Slice Std.U8) (choices : Slice Std.U8)
  (strings1 : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result setup.transfers.Holder error.Abort)
  := do
  let i ← trees.message_bytes setup.transfers.DEPTH
  let i1 ← setup.transfers.TREES
  let cut ← i1 * i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) message { «end» := cut }
  let z ← setup.transfers.nodes strings1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
  let s1 := alloc.vec.Vec.deref v
  let (held, failed) ←
    trees.puncture run.trees setup.transfers.DEPTH s choices s1
  let r ← error.check error.Abort.Transfer (failed = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 ← params.BASE * run.size
    let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let columns1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v1
    let i3 ← setup.transfers.TREES
    let (held1, columns2) ←
      setup.transfers.Holder.take_loop0 { start := 0#usize, «end» := i3 }
        run.trees run.leaf run.bits run.out run.fields run.size message cut
        held columns1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) held1.digits
    let s2 := alloc.vec.Vec.deref v2
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU16 s2
    let s3 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) v3
    let s4 ← lift (Array.to_slice seed)
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    let s5 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v4
    ok (core.result.Result.Ok
      { run, digits := s3, columns := columns2, seed := s5 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      setup.transfers.Holder (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::test]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Holder.test_loop0.body
  (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (answer : Slice Std.U8)
  (weights : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize)))
  (choices : Array Std.U64 3#usize) (iter : core.ops.range.Range Std.Usize)
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some b =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 3#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) weights
    let s3 := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v2 b
    let own ← setup.transfers.weigh_bytes r s2 b s3 i choices
    let i1 ← b + 1#usize
    let i2 ← setup.transfers.SUMS * i1
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) answer
        { start := i2 }
    let sent ← setup.transfers.read_sums s4
    let i3 ← Array.index_usize own 0#usize
    let i4 ← Array.index_usize sent 0#usize
    let i5 ← lift (i3 ^^^ i4)
    let i6 ← Array.index_usize own 1#usize
    let i7 ← Array.index_usize sent 1#usize
    let i8 ← lift (i6 ^^^ i7)
    let i9 ← lift (i5 ||| i8)
    let i10 ← Array.index_usize own 2#usize
    let i11 ← Array.index_usize sent 2#usize
    let i12 ← lift (i10 ^^^ i11)
    let i13 ← lift (i9 ||| i12)
    let off1 ← lift (off ||| i13)
    ok (cont (iter1, off1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::test]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Holder.test_loop0
  (iter : core.ops.range.Range Std.Usize) (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (answer : Slice Std.U8)
  (weights : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 3#usize)))
  (choices : Array Std.U64 3#usize) (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => setup.transfers.Holder.test_loop0.body r s s1 answer
      weights choices iter1 off1)
    (iter, off)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::test]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Holder.test_loop1.body
  (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v
    let s3 ← lift (Array.to_slice (Std.Array.empty Std.U16))
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) out
    let i ← 64#usize * j
    let i1 ← 64#usize * j
    let i2 ← i1 + 32#usize
    let (s4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v1 { start := i, «end» := i2 }
    let s5 ← setup.transfers.Run.string r s2 j s3 s4
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s1
    let s6 := alloc.vec.Vec.deref v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) s
    let s7 := alloc.vec.Vec.deref v3
    let v4 := index_mut_back s5
    let out1 := deref_mut_back v4
    let (v5, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) out1
    let i3 ← 64#usize * j
    let i4 ← i3 + 32#usize
    let i5 ← j + 1#usize
    let i6 ← 64#usize * i5
    let (s8, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v5 { start := i4, «end» := i6 }
    let s9 ← setup.transfers.Run.string r s6 j s7 s8
    let v6 := index_mut_back1 s9
    let out2 := deref_mut_back1 v6
    ok (cont (iter1, out2))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::test]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Holder.test_loop1
  (iter : core.ops.range.Range Std.Usize) (r : setup.transfers.Run)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U16))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => setup.transfers.Holder.test_loop1.body r s s1 iter1
      out1)
    (iter, out)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Holder}::test]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Holder.test
  (self : setup.transfers.Holder) (answer : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let s := alloc.vec.Vec.deref v
  let weights ← setup.transfers.Run.weights self.run s
  let choices ← setup.transfers.read_sums answer
  let i ← setup.transfers.TREES
  let off ←
    setup.transfers.Holder.test_loop0 { start := 0#usize, «end» := i } 
      self.run self.digits self.columns answer weights choices 0#u64
  let i1 ← core.hint.black_box off
  let r ← error.check error.Abort.Transfer (i1 = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 ← 64#usize * count
    let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let out ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v1
    let out1 ←
      setup.transfers.Holder.test_loop1 { start := 0#usize, «end» := count }
        self.run self.digits self.columns out
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [glaze_lasting::setup::transfers::base_string]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.base_string_loop.body
  (value : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (seed : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seed)
  | some i =>
    let i1 ← i / 6#usize
    let f ← Slice.index_usize value i1
    let i2 ← moulin_core.field.Fp.value f
    let i3 ← i % 6#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let i6 ← lift (UScalar.cast .U8 i5)
    let a1 ← Array.update a i i6
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [glaze_lasting::setup::transfers::base_string]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.base_string_loop
  (iter : core.ops.range.Range Std.Usize) (value : Slice moulin_core.field.Fp)
  (seed : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seed1) => setup.transfers.base_string_loop.body value iter1
      seed1)
    (iter, seed)

/-- [glaze_lasting::setup::transfers::base_string]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.base_string
  («prefix» : lanes.Prefix) (t : Std.Usize)
  (value : Slice moulin_core.field.Fp) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let a := Array.repeat 32#usize 0#u8
  let seed ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← 6#usize * setup.transfers.WIDE
  let seed1 ←
    setup.transfers.base_string_loop { start := 0#usize, «end» := i } value
      seed
  let i1 ← lift (UScalar.cast .U64 t)
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed1
  lanes.Prefix.squeeze «prefix» i1 a1 out

/-- [glaze_lasting::setup::transfers::due]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.due
  {T : Type} (x : Option T) : Result (core.result.Result T error.Abort) := do
  core.option.Option.ok_or x error.Abort.State

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::new]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.new
  (sid : Array Std.U8 64#usize) (own : Std.Usize) (partner : Std.Usize)
  (handed : setup.transfers.Handed) (count : Std.Usize) :
  Result setup.transfers.Pair
  := do
  let «name» ← setup.links.pair_name sid own partner
  let grower ← setup.transfers.grows own partner
  ok
    {
      «name»,
      own,
      partner,
      grower,
      count,
      next := 0#usize,
      handed := (some handed),
      under := none,
      chooser := none,
      holder := none,
      sending := none,
      receiving := none
    }

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::hold]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.hold
  (self : setup.transfers.Pair) (run : Std.Usize) (draws1 : draws.Draws)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    setup.transfers.Pair)
  := do
  let (o, o1) := core.option.Option.take self.under
  let r ← setup.transfers.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let seed := Array.repeat 32#usize 0#u8
    let (choices, strings1) := val
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
    let s1 ← draws.Draws.bytes draws1 (Rust.toStr "run-seed") self.partner s
    let run1 ←
      setup.transfers.Run.new self.name self.partner self.own run self.count
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) choices
    let s2 := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) strings1
    let s3 := alloc.vec.Vec.deref v1
    let seed1 := to_slice_mut_back s1
    let a ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) seed1
    let r1 ← setup.transfers.Holder.take run1 incoming s2 s3 a
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s4 ← lift (Array.to_slice seed1)
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      ok (core.result.Result.Ok v2,
        { self with under := o1, holder := (some val1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, { self with under := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, { self with under := o1 })

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::grow]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.grow
  (self : setup.transfers.Pair) (run : Std.Usize) (draws1 : draws.Draws)
  (strings1 : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × setup.transfers.Pair)
  := do
  let a := Array.repeat 864#usize 0#u8
  let roots ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 864#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 864#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) roots
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s1 ← draws.Draws.bytes draws1 (Rust.toStr "run-root") self.partner s
  let run1 ←
    setup.transfers.Run.new self.name self.own self.partner run self.count
  let a2 := index_mut_back s1
  let roots1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      864#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      roots1
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
  let (chooser, out) ← setup.transfers.Chooser.grow run1 s2 strings1
  ok (out, { self with chooser := (some chooser) })

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::base]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.base
  (self : setup.transfers.Pair) : Result lanes.Prefix := do
  let s ← lift (Array.to_slice self.name)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  lanes.Prefix.new (Rust.toStr "glaze-lasting/base") s1

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::first]: loop body 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Pair.first_loop0_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (t : Std.Usize) (d : moulin_core.field.Fp) (key : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (value : moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)))
    (moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← setup.transfers.WIDE * t
    let i2 ← i1 + i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let f1 ← Slice.index_usize key i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul d f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f2
    let (a, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 5#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) value
    let a1 ← Array.update a i f3
    let s1 := deref_mut_back a1
    ok (cont (iter1, s1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::first]: loop 1:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Pair.first_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (value : moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize))
  (t : Std.Usize) (d : moulin_core.field.Fp) (key : Slice moulin_core.field.Fp)
  :
  Result (moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize))
  := do
  loop
    (fun (iter1, value1) => setup.transfers.Pair.first_loop0_loop0.body s t d
      key iter1 value1)
    (iter, value)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::first]: loop body 2:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Pair.first_loop0_loop1.body
  (key : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (value : moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)))
    (moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 5#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) value
    let f ← Array.index_usize a i
    let f1 ← Slice.index_usize key i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (a1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 5#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) value
    let a2 ← Array.update a1 i f2
    let s := deref_mut_back a2
    ok (cont (iter1, s))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::first]: loop 2:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Pair.first_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (value : moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize))
  (key : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize))
  := do
  loop
    (fun (iter1, value1) => setup.transfers.Pair.first_loop0_loop1.body key
      iter1 value1)
    (iter, value)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::first]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Pair.first_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («prefix» : lanes.Prefix)
  (words : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64)
  (strings1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (value : moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize))) (Std.U64
    × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», strings1))
  | some t =>
    let i ← moulin_core.field.P
    let i1 ← i - 1#u64
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) words
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v t
    let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
    let i4 ← i3 >>> 63#i32
    let over1 ← lift («over» ||| i4)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) words
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 t
    let d ← moulin_core.field.Fp.reduce i5
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i6 ← t / 4#usize
    let i7 ← setup.transfers.WIDE * i6
    let key ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v2 { start := i7 }
    let value1 ←
      setup.transfers.Pair.first_loop0_loop0
        { start := 0#usize, «end» := setup.transfers.WIDE } s value t d key
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 5#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) value1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice moulin_core.field.Fp)) a ()
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) strings1
    let i8 ← 64#usize * t
    let i9 ← 64#usize * t
    let i10 ← i9 + 32#usize
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v3 { start := i8, «end» := i10 }
    let s4 ← setup.transfers.base_string «prefix» t s2 s3
    let v4 := index_mut_back s4
    let strings2 := deref_mut_back v4
    let value2 ←
      setup.transfers.Pair.first_loop0_loop1
        { start := 0#usize, «end» := setup.transfers.WIDE } value1 key
    let a1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 5#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) value2
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice moulin_core.field.Fp)) a1 ()
    let (v5, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) strings2
    let i11 ← 64#usize * t
    let i12 ← i11 + 32#usize
    let i13 ← t + 1#usize
    let i14 ← 64#usize * i13
    let (s6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v5 { start := i12, «end» := i14 }
    let s7 ← setup.transfers.base_string «prefix» t s5 s6
    let v6 := index_mut_back1 s7
    let strings3 := deref_mut_back1 v6
    ok (cont (iter1, over1, strings3, value2))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::first]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Pair.first_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («prefix» : lanes.Prefix)
  (words : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) («over» : Std.U64)
  (strings1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (value : moulin_core.secret.Secret (Array moulin_core.field.Fp 5#usize)) :
  Result (Std.U64 × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, over1, strings2, value1) =>
      setup.transfers.Pair.first_loop0.body s s1 «prefix» words iter1 over1
      strings2 value1)
    (iter, «over», strings1, value)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::first]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.first
  (self : setup.transfers.Pair) (draws1 : draws.Draws)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    setup.transfers.Pair)
  := do
  let (o, o1) := core.option.Option.take self.handed
  let r ← setup.transfers.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «prefix» ← setup.transfers.Pair.base { self with handed := o1 }
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val.wide
    let i := alloc.vec.Vec.len v
    let i1 ← setup.transfers.WIDE * params.BASE
    let b : Bool ←
      if i = i1
      then
        do
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val.other
        let i2 := alloc.vec.Vec.len v1
        let i3 ← setup.transfers.WIDE * params.BASE
        let i4 ← i3 / 4#usize
        ok (i2 = i4)
      else ok false
    let r1 ← error.check error.Abort.State b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v1 ← moulin_core.pack.Vector.values params.BASE
      let v2 ← moulin_core.pack.Vector.read_words v1 incoming
      let words ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) v2
      let i2 ← 64#usize * params.BASE
      let v3 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
      let strings1 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v3
      let a := Array.repeat 5#usize moulin_core.field.Fp.ZERO
      let value ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          5#usize (zeroize.Zeroize.Blanket
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) a
      let («over», strings2) ←
        setup.transfers.Pair.first_loop0
          { start := 0#usize, «end» := params.BASE } val.wide val.other
          «prefix» words 0#u64 strings1 value
      let i3 ← core.hint.black_box «over»
      let r2 ← error.check error.Abort.Form (i3 = 0#u64)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) strings2
        let s := alloc.vec.Vec.deref v4
        let (v5, self1) ←
          setup.transfers.Pair.grow { self with handed := o1 } 1#usize draws1 s
        ok (core.result.Result.Ok v5, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r3, { self with handed := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, { self with handed := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, { self with handed := o1 })

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::choose]: loop body 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.transfers.Pair.choose_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («prefix» : lanes.Prefix) (bits : zeroize.Zeroizing (Array Std.U8 27#usize))
  (iter : core.ops.range.Range Std.Usize)
  (choices : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (strings1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (d : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (choices, strings1, d))
  | some t =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 27#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bits
    let i ← t / 8#usize
    let i1 ← Array.index_usize a i
    let i2 ← t % 8#usize
    let i3 ← i1 >>> i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) choices
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        t
    let i4 ← lift (i3 &&& 1#u8)
    let v1 := index_mut_back i4
    let choices1 := deref_mut_back v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) choices1
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 t
    let i6 ← lift (UScalar.cast .U64 i5)
    let f ← moulin_core.field.Fp.reduce i6
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 t
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v4, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) d
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v4 t
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i7 ← setup.transfers.WIDE * t
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v5 { start := i7 }
    let (v6, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) strings1
    let i8 ← 32#usize * t
    let i9 ← t + 1#usize
    let i10 ← 32#usize * i9
    let (s3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v6 { start := i8, «end» := i10 }
    let s4 ← setup.transfers.base_string «prefix» t s2 s3
    let v7 := index_mut_back2 s4
    let strings2 := deref_mut_back2 v7
    let v8 := index_mut_back1 f2
    let d1 := deref_mut_back1 v8
    ok (cont (iter1, choices1, strings2, d1))

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::choose]: loop 0:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.transfers.Pair.choose_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («prefix» : lanes.Prefix) (bits : zeroize.Zeroizing (Array Std.U8 27#usize))
  (choices : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (strings1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (d : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, choices1, strings2, d1) =>
      setup.transfers.Pair.choose_loop.body s s1 «prefix» bits iter1 choices1
      strings2 d1)
    (iter, choices, strings1, d)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::choose]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.choose
  (self : setup.transfers.Pair) (draws1 : draws.Draws) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    setup.transfers.Pair)
  := do
  let (o, o1) := core.option.Option.take self.handed
  let r ← setup.transfers.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «prefix» ← setup.transfers.Pair.base { self with handed := o1 }
    let a := Array.repeat 27#usize 0#u8
    let bits ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 27#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val.wide
    let i := alloc.vec.Vec.len v
    let i1 ← setup.transfers.WIDE * params.BASE
    let b : Bool ←
      if i = i1
      then
        do
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val.other
        let i2 := alloc.vec.Vec.len v1
        ok (i2 = params.BASE)
      else ok false
    let r1 ← error.check error.Abort.State b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (a1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 27#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) bits
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let s1 ← draws.Draws.bytes draws1 (Rust.toStr "base-bit") self.partner s
      let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.BASE
      let choices ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v1
      let i2 ← 32#usize * params.BASE
      let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
      let strings1 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v2
      let v3 ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO params.BASE
      let d ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
      let a2 := index_mut_back s1
      let bits1 := deref_mut_back a2
      let (choices1, strings2, d1) ←
        setup.transfers.Pair.choose_loop
          { start := 0#usize, «end» := params.BASE } val.wide val.other
          «prefix» bits1 choices strings1 d
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) d1
      let s2 := alloc.vec.Vec.deref v4
      let v5 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
      ok (core.result.Result.Ok v5,
        { self with handed := o1, under := (some (choices1, strings2)) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, { self with handed := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, { self with handed := o1 })

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::step]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.step
  (self : setup.transfers.Pair) (turn : Std.Usize) (draws1 : draws.Draws)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    setup.transfers.Pair)
  := do
  let b : Bool ←
    if turn = self.next
    then
      if turn < 8#usize
      then
        do
        let i ← setup.transfers.column_bytes 1#usize self.count
        let i1 ← 8#usize * setup.transfers.WORDS
        ok (i <= i1)
      else ok false
    else ok false
  let r ← error.check error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← self.next + 1#usize
    let size ←
      if turn = 0#usize
      then ok 0#usize
      else
        do
        let i1 ← turn - 1#usize
        setup.transfers.bytes i1 (¬ self.grower) self.count
    let i1 := Slice.len incoming
    let r1 ← error.check error.Abort.Form (i1 = size)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 ← turn % 2#usize
      if self.grower != (i2 = 1#usize)
      then
        ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
          { self with next := i })
      else
        match turn.val with
        | 0 => setup.transfers.Pair.choose { self with next := i } draws1
        | 1 =>
          setup.transfers.Pair.first { self with next := i } draws1 incoming
        | 2 =>
          let i3 ← 2#usize / 4#usize
          let i4 ← 1#usize + i3
          setup.transfers.Pair.hold { self with next := i } i4 draws1 incoming
        | 5 =>
          let i3 ← 5#usize / 4#usize
          let i4 ← 1#usize + i3
          setup.transfers.Pair.hold { self with next := i } i4 draws1 incoming
        | 3 =>
          let (o, o1) := core.option.Option.take self.chooser
          let r2 ← setup.transfers.due o
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i3 ← self.count + params.BASE
            let ((choices, strings1), out) ←
              setup.transfers.Chooser.answer val incoming i3
            let v ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) choices
            let s := alloc.vec.Vec.deref v
            let (s1, s2) ← core.slice.Slice.split_at s self.count
            let v1 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) strings1
            let s3 := alloc.vec.Vec.deref v1
            let i4 ← 32#usize * self.count
            let (s4, s5) ← core.slice.Slice.split_at s3 i4
            let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
            let s6 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) v2
            let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
            let s7 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) v3
            let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            let s8 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) v4
            let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
            let s9 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) v5
            ok (core.result.Result.Ok out,
              {
                self
                  with
                  next := i,
                  under := (some (s8, s9)),
                  chooser := o1,
                  receiving := (some (s6, s7))
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r3, { self with next := i, chooser := o1 })
        | 4 =>
          let (o, o1) := core.option.Option.take self.holder
          let r2 ← setup.transfers.due o
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i3 ← self.count + params.BASE
            let r3 ← setup.transfers.Holder.test val incoming i3
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let v ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) val1
              let i4 ← 64#usize * self.count
              let s ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
                  { «end» := i4 }
              let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
              let s1 ←
                moulin_core.secret.Secret.new
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) v1
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) val1
              let i5 ← 64#usize * self.count
              let s2 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v2
                  { start := i5 }
              let (v3, self1) ←
                setup.transfers.Pair.grow
                  { self with next := i, holder := o1, sending := (some s1) }
                  2#usize draws1 s2
              ok (core.result.Result.Ok v3, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                  residual
              ok (r4, { self with next := i, holder := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r3, { self with next := i, holder := o1 })
        | 6 =>
          let (o, o1) := core.option.Option.take self.chooser
          let r2 ← setup.transfers.due o
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (picked, out) ←
              setup.transfers.Chooser.answer val incoming self.count
            ok (core.result.Result.Ok out,
              { self with next := i, chooser := o1, receiving := (some picked)
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r3, { self with next := i, chooser := o1 })
        | _ =>
          let (o, o1) := core.option.Option.take self.holder
          let r2 ← setup.transfers.due o
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r3 ← setup.transfers.Holder.test val incoming self.count
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                { self with next := i, holder := o1, sending := (some val1) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                  residual
              ok (r4, { self with next := i, holder := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r3, { self with next := i, holder := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, { self with next := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::turn]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.turn
  (self : setup.transfers.Pair) (turn : Std.Usize) (draws1 : draws.Draws)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    setup.transfers.Pair)
  := do
  let (out, self1) ← setup.transfers.Pair.step self turn draws1 incoming
  let b ← core.result.Result.is_err out
  if b
  then
    ok (out,
      {
        self1
          with
          next := core.num.Usize.MAX,
          handed := none,
          under := none,
          chooser := none,
          holder := none,
          sending := none,
          receiving := none
      })
  else ok (out, self1)

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::sending]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.impl.sending
  (self : setup.transfers.Pair) :
  Result ((Option (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) ×
    setup.transfers.Pair)
  := do
  let (o, o1) := core.option.Option.take self.sending
  ok (o, { self with sending := o1 })

/-- [glaze_lasting::setup::transfers::{glaze_lasting::setup::transfers::Pair}::receiving]:
    Source: 'glaze/lasting/src/setup/transfers.rs' -/
def _root_.glaze_lasting.setup.transfers.Pair.impl.receiving
  (self : setup.transfers.Pair) :
  Result ((Option ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) ×
    setup.transfers.Pair)
  := do
  let (o, o1) := core.option.Option.take self.receiving
  ok (o, { self with receiving := o1 })

end glaze_lasting
