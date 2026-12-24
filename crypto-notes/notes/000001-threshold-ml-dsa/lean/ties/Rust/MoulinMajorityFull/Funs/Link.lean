-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.CoreSrcOption
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.PackedCommit
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Guard
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Line
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::link::others]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.others_loop.body
  (i : Std.Usize) (place : Std.Usize) (others : alloc.vec.Vec Std.Usize)
  (other : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (alloc.vec.Vec
    Std.Usize))
  := do
  if other < i
  then
    let others1 ←
      if other != place
      then alloc.vec.Vec.push others other
      else ok others
    let other1 ← other + 1#usize
    ok (cont (others1, other1))
  else ok (done others)

/-- [moulin_majority_full::link::others]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.others_loop
  (i : Std.Usize) (place : Std.Usize) (others : alloc.vec.Vec Std.Usize)
  (other : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (others1, other1) => link.others_loop.body i place others1 other1)
    (others, other)

/-- [moulin_majority_full::link::others]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.others
  (places : core.ops.range.Range Std.Usize) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← places.end - places.start
  let others := alloc.vec.Vec.with_capacity Std.Usize i
  link.others_loop places.end place others places.start

/-- [moulin_majority_full::link::RUN_KEY]
    Source: 'moulin/majority-full/src/link.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.link.RUN_KEY : Std.Usize := 64#usize

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::run_key]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.run_key
  (self : link.Link) (other : Std.Usize) : Result (Slice Std.U8) := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let packed1 : Bool ←
    match q.kind with
    | task.Kind.KeyGeneration => ok false
    | task.Kind.Batch => ok false
    | task.Kind.Resharing => ok false
    | task.Kind.Packed => ok true
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let b ← quorum.Quorum.is_dealer q1 self.place
  let dealt1 : Bool ←
    if b
    then ok true
    else
      do
      let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
      quorum.Quorum.is_dealer q2 other
  massert (packed1 || dealt1)
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.run_keys
  let i ← link.RUN_KEY * other
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := i }
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s { «end» := link.RUN_KEY }

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::stream_of]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.stream_of
  (self : link.Link) (label : Str) (i : Std.Usize) (j : Std.Usize)
  (more : Slice Std.U8) :
  Result hash.Stream
  := do
  let other ← if i = self.place
              then ok j
              else ok i
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let first ← quorum.Quorum.wide q i
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let second ← quorum.Quorum.wide q1 j
  let s ← link.Link.run_key self other
  let s1 ← lift (Array.to_slice first)
  let s2 ← lift (Array.to_slice second)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, more ]))
  hash.g_under s label s3

/-- [moulin_majority_full::link::PAIR_KEY]
    Source: 'moulin/majority-full/src/link.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.link.PAIR_KEY : Std.Usize := 64#usize

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::key]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.key
  (self : link.Link) (other : Std.Usize) : Result (Slice Std.U8) := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.keys
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s
  let i ← link.PAIR_KEY * other
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := i }
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s1 { «end» := link.PAIR_KEY }

/-- [moulin_majority_full::link::lower_first]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.lower_first
  (place : Std.Usize) (other : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  if place < other
  then ok (Array.make 2#usize [ place, other ])
  else ok (Array.make 2#usize [ other, place ])

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::pad_stream]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.pad_stream
  (self : link.Link) (label : Str) (pad : link.Pad) (other : Std.Usize) :
  Result hash.Stream
  := do
  let a ← link.lower_first self.place other
  let low ← Array.index_usize a 0#usize
  let high ← Array.index_usize a 1#usize
  match pad with
  | link.Pad.Run number =>
    let s ← lift (Array.to_slice number)
    link.Link.stream_of self label low high s
  | link.Pad.Pair modulus =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let low1 ← quorum.Quorum.part q low
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let high1 ← quorum.Quorum.part q1 high
    let s ← link.Link.key self other
    let s1 ← lift (Array.to_slice self.rid)
    let s2 := alloc.vec.Vec.deref low1
    let s3 := alloc.vec.Vec.deref high1
    let s4 ← lift (Array.to_slice modulus)
    let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
    hash.prf s (Rust.toStr "pad") s5

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::add_pads]: loop body 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.add_pads_loop0_loop0.body
  (self : link.Link) (label : Str) (pad : link.Pad) (others : Slice Std.Usize)
  (last : Std.Usize) (streams : alloc.vec.Vec hash.Stream)
  (adds : secret.Secret (alloc.vec.Vec Bool)) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec hash.Stream) × (secret.Secret
    (alloc.vec.Vec Bool)) × Std.Usize) (link.Link × (alloc.vec.Vec hash.Stream)
    × (secret.Secret (alloc.vec.Vec Bool))))
  := do
  if k < last
  then
    let i ← Slice.index_usize others k
    let s ← link.Link.pad_stream self label pad i
    let streams1 ← alloc.vec.Vec.push streams s
    let i1 ← Slice.index_usize others k
    let adds1 ←
      secret.SecretVec.push Bool.Insts.ZeroizeDefaultIsZeroes adds (self.place
        < i1)
    let k1 ← k + 1#usize
    ok (cont (streams1, adds1, k1))
  else ok (done (self, streams, adds))

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::add_pads]: loop 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.add_pads_loop0_loop0
  (self : link.Link) (label : Str) (pad : link.Pad) (others : Slice Std.Usize)
  (last : Std.Usize) (streams : alloc.vec.Vec hash.Stream)
  (adds : secret.Secret (alloc.vec.Vec Bool)) (k : Std.Usize) :
  Result (link.Link × (alloc.vec.Vec hash.Stream) × (secret.Secret
    (alloc.vec.Vec Bool)))
  := do
  loop
    (fun (streams1, adds1, k1) => link.Link.add_pads_loop0_loop0.body self
      label pad others last streams1 adds1 k1)
    (streams, adds, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::add_pads]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.add_pads_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (label : Str) (pad : link.Pad)
  (others : Slice Std.Usize) (self : link.Link) (values : Slice F)
  (first : Std.Usize) :
  Result (ControlFlow (link.Link × (Slice F) × Std.Usize) (Slice F))
  := do
  let i := Slice.len others
  if first < i
  then
    let i1 := Slice.len others
    let i2 ← i1 - first
    let last ← if i2 < 4#usize
               then ok (Slice.len others)
               else first + 4#usize
    let i3 ← last - first
    let streams := alloc.vec.Vec.with_capacity hash.Stream i3
    let i4 ← last - first
    let v := alloc.vec.Vec.with_capacity Bool i4
    let adds ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        Bool.Insts.ZeroizeDefaultIsZeroes) v
    let (self1, streams1, adds1) ←
      link.Link.add_pads_loop0_loop0 self label pad others last streams adds
        first
    let count := Slice.len values
    let a := Array.repeat 4#usize 0#usize
    let i5 ← last - first
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize)) a
        { «end» := i5 }
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        Bool.Insts.ZeroizeDefaultIsZeroes) adds1
    let s1 := alloc.vec.Vec.deref v1
    let values1 ← hash.draws_into fieldScalarInst streams1 count values s s1
    ok (cont (self1, values1, last))
  else ok (done values)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::add_pads]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.add_pads_loop0
  {F : Type} (fieldScalarInst : field.Scalar F) (self : link.Link)
  (values : Slice F) (label : Str) (pad : link.Pad) (others : Slice Std.Usize)
  (first : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (self1, values1, first1) => link.Link.add_pads_loop0.body
      fieldScalarInst label pad others self1 values1 first1)
    (self, values, first)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::add_pads]:
    Source: 'moulin/majority-full/src/link.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.Link.add_pads
  {F : Type} (fieldScalarInst : field.Scalar F) (self : link.Link)
  (values : Slice F) (label : Str) (pad : link.Pad) (others : Slice Std.Usize)
  :
  Result (Slice F)
  := do
  link.Link.add_pads_loop0 fieldScalarInst self values label pad others 0#usize

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::add_pad]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.add_pad
  {F : Type} (fieldScalarInst : field.Scalar F) (self : link.Link)
  (side : quorum.Side) (values : Slice F) (label : Str) (pad : link.Pad) :
  Result (Slice F)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let places ← quorum.Quorum.places q side
  massert (places.start <= self.place)
  massert (self.place < places.end)
  let others ← link.others places self.place
  let s := alloc.vec.Vec.deref others
  link.Link.add_pads fieldScalarInst self values label pad s

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::pad_run]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.pad_run
  {F : Type} (fieldScalarInst : field.Scalar F) (self : link.Link)
  (label : Str) (number : Std.Usize) (side : quorum.Side) (values : Slice F) :
  Result (Slice F)
  := do
  let i ← lift (UScalar.cast .U16 number)
  let a ← lift (core.num.U16.to_le_bytes i)
  link.Link.add_pad fieldScalarInst self side values label (link.Pad.Run a)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::seed]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.seed
  (self : link.Link) (c : Std.Usize) : Result (Slice Std.U8) := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.seeds
  let i ← link.RUN_KEY * c
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := i }
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s { «end» := link.RUN_KEY }

/-- [moulin_majority_full::link::TOLD]
    Source: 'moulin/majority-full/src/link.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.link.TOLD : Std.Usize := 192#usize

/-- [moulin_majority_full::link::in_range]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.in_range (holds1 : Bool) : Result (core.result.Result Unit End) := do
  check Test.Encoding holds1

/-- [moulin_majority_full::link::entries]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.entries_loop.body
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (entries : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (secret.Secret (alloc.vec.Vec Std.U8))) × Std.Usize) (alloc.vec.Vec
    (secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let i1 := alloc.vec.Vec.len data
  if i < i1
  then
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) data i
    let (v1, v2) := core.mem.replace v (alloc.vec.Vec.new Std.U8)
    let s ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v1
    let entries1 ← alloc.vec.Vec.push entries s
    let i2 ← i + 1#usize
    let data1 := index_mut_back v2
    ok (cont (data1, entries1, i2))
  else ok (done entries)

/-- [moulin_majority_full::link::entries]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.entries_loop
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (entries : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  (i : Std.Usize) :
  Result (alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (data1, entries1, i1) => link.entries_loop.body data1 entries1 i1)
    (data, entries, i)

/-- [moulin_majority_full::link::entries]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.entries
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len data
  let entries :=
    alloc.vec.Vec.with_capacity (secret.Secret (alloc.vec.Vec Std.U8)) i
  link.entries_loop data entries 0#usize

/-- [moulin_majority_full::link::is_echo]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.is_echo (route : wire.Route) : Result Bool := do
  match route with
  | wire.Route.Listed => ok false
  | wire.Route.Summed => ok false
  | wire.Route.Echo _ => ok true
  | wire.Route.Direct => ok false
  | wire.Route.Dealt => ok false
  | wire.Route.Told => ok false
  | wire.Route.Kept => ok false
  | wire.Route.Added => ok false
  | wire.Route.Spread _ => ok false
  | wire.Route.Pack => ok false
  | wire.Route.Give => ok false

/-- [moulin_majority_full::link::tag_name]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.tag_name (route : wire.Route) : Result (Option wire.Name) := do
  match route with
  | wire.Route.Listed => ok none
  | wire.Route.Summed => ok none
  | wire.Route.Echo «name» => ok (some «name»)
  | wire.Route.Direct => ok none
  | wire.Route.Dealt => ok none
  | wire.Route.Told => ok none
  | wire.Route.Kept => ok none
  | wire.Route.Added => ok none
  | wire.Route.Spread «name» => ok (some «name»)
  | wire.Route.Pack => ok none
  | wire.Route.Give => ok none

/-- [moulin_majority_full::link::same]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (differ : Std.U8) (k : Std.Usize) :
  Result (ControlFlow (Std.U8 × Std.Usize) Std.U8)
  := do
  let i := Slice.len a
  if k < i
  then
    let i1 ← Slice.index_usize a k
    let i2 ← Slice.index_usize b k
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    let k1 ← k + 1#usize
    ok (cont (differ1, k1))
  else ok (done differ)

/-- [moulin_majority_full::link::same]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.same_loop
  (a : Slice Std.U8) (b : Slice Std.U8) (differ : Std.U8) (k : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (differ1, k1) => link.same_loop.body a b differ1 k1)
    (differ, k)

/-- [moulin_majority_full::link::same]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let differ ← link.same_loop a b 0#u8 0#usize
    let i2 ← core.hint.black_box differ
    ok (i2 = 0#u8)

/-- [moulin_majority_full::link::tag_of]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.tag_of
  (key1 : Slice Std.U8) («name» : Slice Std.U8) (i : Slice Std.U8)
  (j : Slice Std.U8) (digest : Array Std.U8 64#usize) (x : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice digest)
  let s1 ← lift (Array.to_slice (Array.make 5#usize [ «name», i, j, s, x ]))
  let s2 ← hash.prf key1 (Rust.toStr "echo") s1
  let (a, _) ← hash.Stream.bytes 32#usize s2
  ok a

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tag]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.tag
  (self : link.Link) («name» : wire.Name) (more : Slice Std.U8) (i : Std.Usize)
  (j : Std.Usize) (x : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let other ← if i = self.place
              then ok j
              else ok i
  let named ← wire.Name.bytes «name»
  let named1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 named more
  let s ← link.Link.key self other
  let s1 := alloc.vec.Vec.deref named1
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let v ← quorum.Quorum.part q i
  let s2 := alloc.vec.Vec.deref v
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let v1 ← quorum.Quorum.part q1 j
  let s3 := alloc.vec.Vec.deref v1
  link.tag_of s s1 s2 s3 self.digest x

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_in]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.tags_in_loop.body
  (self : link.Link) (received : link.received.Received) (i : Std.Usize)
  («name» : wire.Name) (senders : Slice Std.Usize) (echo : Bool)
  (tested : alloc.vec.Vec Bool) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Bool) × Std.Usize) (alloc.vec.Vec Bool))
  := do
  let i1 := Slice.len senders
  if k < i1
  then
    let x ←
      if echo
      then
        do
        let i2 ← Slice.index_usize senders k
        link.received.Received.entry received i i2
      else link.received.Received.direct received i k
    let f ← link.received.Received.field received i
    let s := alloc.vec.Vec.deref f.named
    let i2 ← Slice.index_usize senders k
    let a ← link.Link.tag self «name» s i2 self.place x
    let s1 ← lift (Array.to_slice a)
    let s2 ← link.received.Received.tag received i k
    let one ← link.same s1 s2
    let tested1 ← alloc.vec.Vec.push tested one
    let k1 ← k + 1#usize
    ok (cont (tested1, k1))
  else ok (done tested)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_in]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.tags_in_loop
  (self : link.Link) (received : link.received.Received) (i : Std.Usize)
  («name» : wire.Name) (senders : Slice Std.Usize) (echo : Bool)
  (tested : alloc.vec.Vec Bool) (k : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (tested1, k1) => link.Link.tags_in_loop.body self received i «name»
      senders echo tested1 k1)
    (tested, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_in]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.tags_in
  (self : link.Link) (received : link.received.Received) (i : Std.Usize)
  («name» : wire.Name) (senders : Slice Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  let f ← link.received.Received.field received i
  let r ← wire.Field.route f
  let echo ← link.is_echo r
  let i1 := Slice.len senders
  let tested := alloc.vec.Vec.with_capacity Bool i1
  link.Link.tags_in_loop self received i «name» senders echo tested 0#usize

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::test_tags]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.test_tags_loop0.body
  (tested : alloc.vec.Vec Bool) (all : Bool) (k : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i := alloc.vec.Vec.len tested
  if k < i
  then
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) tested k
    let k1 ← k + 1#usize
    ok (cont (all && b, k1))
  else ok (done all)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::test_tags]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.test_tags_loop0
  (tested : alloc.vec.Vec Bool) (all : Bool) (k : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (all1, k1) => link.Link.test_tags_loop0.body tested all1 k1)
    (all, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::test_tags]: loop body 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.test_tags_loop1.body
  (tested : alloc.vec.Vec Bool) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len tested
  if k < i
  then
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) tested k
    if b
    then let k1 ← k + 1#usize
         ok (cont k1)
    else ok (done k)
  else ok (done k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::test_tags]: loop 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.test_tags_loop1
  (tested : alloc.vec.Vec Bool) (k : Std.Usize) : Result Std.Usize := do
  loop
    (fun k1 => link.Link.test_tags_loop1.body tested k1)
    k

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::test_tags]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.test_tags
  (self : link.Link) (received : link.received.Received) (i : Std.Usize) :
  Result ((core.result.Result Unit End) × link.Link)
  := do
  let field1 ← link.received.Received.field received i
  let r ← wire.Field.route field1
  let o ← link.tag_name r
  match o with
  | none => ok (core.result.Result.Ok (), self)
  | some «name» =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let b ← wire.Field.takes field1 q self.place
    if b
    then
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
      let r1 ← quorum.Quorum.places q1 field1.from
      let senders ← link.others r1 self.place
      let s := alloc.vec.Vec.deref senders
      let tested ← link.Link.tags_in self received i «name» s
      let all ← link.Link.test_tags_loop0 tested true 0#usize
      let b1 ← holds Test.EchoTag all
      if b1
      then ok (core.result.Result.Ok (), self)
      else
        let q2 ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
        let b2 ← task.Kind.is_batch q2.kind
        if b2
        then
          let k ← link.Link.test_tags_loop1 tested 0#usize
          let i1 := alloc.vec.Vec.len tested
          let complaint ←
            if k < i1
            then
              do
              let q3 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
              let i2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) senders k
              let i3 ← quorum.Quorum.point q3 i2
              let v ← alloc.vec.FromVecArray.from (Array.make 1#usize [ i3 ])
              ok (some v)
            else ok none
          let l ← link.line.Line.leave self.line complaint
          ok (core.result.Result.Err (End.Failed Test.EchoTag),
            { self with line := l })
        else ok (core.result.Result.Err (End.Failed Test.EchoTag), self)
    else ok (core.result.Result.Ok (), self)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::own_run_keys]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.own_run_keys_loop.body
  (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (partners : alloc.vec.Vec Std.Usize)
  (keys : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let i4 := alloc.vec.Vec.len partners
  if k < i4
  then
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let s2 ←
      link.Link.run_key
        {
          line := l,
          quorum := a,
          place := i,
          keys := a1,
          rid := a2,
          digest := a3,
          round := i1,
          run_keys := s,
          seeds := s1,
          mode := i2,
          passed := i3,
          deals := o
        } i5
    let keys1 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes keys
        s2
    let k1 ← k + 1#usize
    ok (cont (keys1, k1))
  else ok (done keys)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::own_run_keys]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.own_run_keys_loop
  (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (keys : secret.Secret (alloc.vec.Vec Std.U8))
  (partners : alloc.vec.Vec Std.Usize) (k : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (keys1, k1) => link.Link.own_run_keys_loop.body l a i a1 a2 a3 i1 s s1
      i2 i3 o partners keys1 k1)
    (keys, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::own_run_keys]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.own_run_keys
  (self : link.Link) : Result (secret.Secret (alloc.vec.Vec Std.U8)) := do
  let keys ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.run_keys
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok keys
  else
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let partners ← quorum.Quorum.partners q self.place
    link.Link.own_run_keys_loop self.line self.quorum self.place self.keys
      self.rid self.digest self.round self.run_keys self.seeds self.mode
      self.passed self.deals keys partners 0#usize

/-- [moulin_majority_full::link::DISCLOSES]
    Source: 'moulin/majority-full/src/link.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.link.DISCLOSES : Std.U64 := 1#u64

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::wait]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.wait
  (self : link.Link) (message : Option (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.Reply End) × link.Link)
  := do
  let (r, l) ← link.line.Line.trade self.line message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← check Test.EndAllowed (self.mode = link.DISCLOSES)
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let disclosed ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
        let v ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) self.seeds
        let s := alloc.vec.Vec.deref v
        let disclosed1 ←
          secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes
            disclosed s
        let s1 ← link.Link.own_run_keys { self with line := l }
        let v1 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) s1
        let s2 := alloc.vec.Vec.deref v1
        let disclosed2 ←
          secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes
            disclosed1 s2
        let (v2, _) ←
          secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) disclosed2
        let (v3, _) ←
          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v2
        let l1 ← link.line.Line.leave l (some v3)
        ok (core.result.Result.Err End.Disclosed, { self with line := l1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Reply (core.convert.FromSame End) residual
        ok (r2, { self with line := l })
    | some reply => ok (core.result.Result.Ok reply, { self with line := l })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Reply (core.convert.FromSame End) residual
    ok (r1, { self with line := l })

/-- [moulin_majority_full::link::take_listed]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.take_listed_loop.body
  (listed : Slice Std.Usize)
  (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  (taken : alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8))))
  (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8)))) ×
    Std.Usize) (alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec
    Std.U8)))))
  := do
  let i := Slice.len listed
  if k < i
  then
    let i1 ← Slice.index_usize listed k
    let i2 ← Slice.index_usize listed k
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (secret.Secret (alloc.vec.Vec Std.U8))) data i2
    let (s1, s2) ←
      core.mem.take (secret.Secret.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes)) s
    let taken1 ← alloc.vec.Vec.push taken (i1, s1)
    let k1 ← k + 1#usize
    let data1 := index_mut_back s2
    ok (cont (data1, taken1, k1))
  else ok (done taken)

/-- [moulin_majority_full::link::take_listed]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.take_listed_loop
  (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  (listed : Slice Std.Usize)
  (taken : alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8))))
  (k : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (data1, taken1, k1) => link.take_listed_loop.body listed data1 taken1
      k1)
    (data, taken, k)

/-- [moulin_majority_full::link::take_listed]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.take_listed
  (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  (listed : Slice Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let i := Slice.len listed
  let taken :=
    alloc.vec.Vec.with_capacity (Std.Usize × (secret.Secret (alloc.vec.Vec
      Std.U8))) i
  link.take_listed_loop data listed taken 0#usize

/-- [moulin_majority_full::link::is_listed]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.is_listed (route : wire.Route) : Result Bool := do
  match route with
  | wire.Route.Listed => ok true
  | wire.Route.Summed => ok false
  | wire.Route.Echo _ => ok true
  | wire.Route.Direct => ok false
  | wire.Route.Dealt => ok false
  | wire.Route.Told => ok false
  | wire.Route.Kept => ok false
  | wire.Route.Added => ok false
  | wire.Route.Spread _ => ok false
  | wire.Route.Pack => ok false
  | wire.Route.Give => ok false

/-- [moulin_majority_full::link::is_spread]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.is_spread (route : wire.Route) : Result Bool := do
  match route with
  | wire.Route.Listed => ok false
  | wire.Route.Summed => ok false
  | wire.Route.Echo _ => ok false
  | wire.Route.Direct => ok false
  | wire.Route.Dealt => ok false
  | wire.Route.Told => ok false
  | wire.Route.Kept => ok false
  | wire.Route.Added => ok false
  | wire.Route.Spread _ => ok true
  | wire.Route.Pack => ok false
  | wire.Route.Give => ok false

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::testers]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.testers
  (self : link.Link) (field1 : wire.Field) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let r ← wire.Field.takers field1 q
  link.others r self.place

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_out]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.tags_out_loop0.body
  (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum)
  (me : Std.Usize) (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U64) (i2 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals)) (field1 : wire.Field)
  («name» : wire.Name) (testers : alloc.vec.Vec Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec Std.U8)) (each : Std.Usize)
  (tags : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let i3 := alloc.vec.Vec.len testers
  if k < i3
  then
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        testers k
    let s2 := alloc.vec.Vec.deref field1.named
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) rows
    let i4 ← each * j
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i4 }
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s3
        { «end» := each }
    let a4 ←
      link.Link.tag
        {
          line := l,
          quorum := a,
          place := me,
          keys := a1,
          rid := a2,
          digest := a3,
          round := i,
          run_keys := s,
          seeds := s1,
          mode := i1,
          passed := i2,
          deals := o
        } «name» s2 self.place j s4
    let s5 ← lift (Array.to_slice a4)
    let tags1 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes tags
        s5
    let k1 ← k + 1#usize
    ok (cont (tags1, k1))
  else ok (done tags)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_out]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.tags_out_loop0
  (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum)
  (me : Std.Usize) (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U64) (i2 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals)) (field1 : wire.Field)
  («name» : wire.Name) (testers : alloc.vec.Vec Std.Usize)
  (tags : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec Std.U8)) (each : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (tags1, k1) => link.Link.tags_out_loop0.body self l a me a1 a2 a3 i s
      s1 i1 i2 o field1 «name» testers rows each tags1 k1)
    (tags, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_out]: loop body 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.tags_out_loop1.body
  (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum)
  (me : Std.Usize) (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U64) (i2 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals)) (field1 : wire.Field)
  («name» : wire.Name) (entry : Slice Std.U8)
  (testers : alloc.vec.Vec Std.Usize)
  (tags : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let i3 := alloc.vec.Vec.len testers
  if k < i3
  then
    let s2 := alloc.vec.Vec.deref field1.named
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        testers k
    let a4 ←
      link.Link.tag
        {
          line := l,
          quorum := a,
          place := me,
          keys := a1,
          rid := a2,
          digest := a3,
          round := i,
          run_keys := s,
          seeds := s1,
          mode := i1,
          passed := i2,
          deals := o
        } «name» s2 self.place i4 entry
    let s3 ← lift (Array.to_slice a4)
    let tags1 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes tags
        s3
    let k1 ← k + 1#usize
    ok (cont (tags1, k1))
  else ok (done tags)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_out]: loop 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.tags_out_loop1
  (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum)
  (me : Std.Usize) (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U64) (i2 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals)) (field1 : wire.Field)
  («name» : wire.Name) (entry : Slice Std.U8)
  (testers : alloc.vec.Vec Std.Usize)
  (tags : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (tags1, k1) => link.Link.tags_out_loop1.body self l a me a1 a2 a3 i s
      s1 i1 i2 o field1 «name» entry testers tags1 k1)
    (tags, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::tags_out]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.tags_out
  (self : link.Link) (field1 : wire.Field) («name» : wire.Name)
  (entry : Slice Std.U8) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let testers ← link.Link.testers self field1
  let quorum1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let i := alloc.vec.Vec.len testers
  let i1 ← wire.TAG * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let tags ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let r ← wire.Field.route field1
  let b ← link.is_spread r
  if b
  then
    let rows ← wire.Field.spread field1 quorum1 entry
    let v1 ← wire.Field.symbols field1 quorum1
    let each ← wire.Vector.len v1
    link.Link.tags_out_loop0 self self.line self.quorum self.place self.keys
      self.rid self.digest self.round self.run_keys self.seeds self.mode
      self.passed self.deals field1 «name» testers tags 0#usize rows each
  else
    link.Link.tags_out_loop1 self self.line self.quorum self.place self.keys
      self.rid self.digest self.round self.run_keys self.seeds self.mode
      self.passed self.deals field1 «name» entry testers tags 0#usize

/-- [moulin_majority_full::link::REPLAYS]
    Source: 'moulin/majority-full/src/link.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.link.REPLAYS : Std.U64 := 2#u64

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::form]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.form_loop0.body
  (self : link.Link) (i : Std.U64) (fields : Slice wire.Field)
  (quorum1 : quorum.Quorum) (length : Std.Usize) (i1 : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i2 := Slice.len fields
  if i1 < i2
  then
    let untagged ←
      if i = link.REPLAYS
      then
        do
        let f ← Slice.index_usize fields i1
        wire.Field.tags_in f quorum1 self.place
      else ok 0#usize
    let f ← Slice.index_usize fields i1
    let v ← wire.Field.sent_in f quorum1 self.place
    let s := alloc.vec.Vec.deref v
    let i3 ← wire.len s
    let i4 ← i3 - untagged
    let length1 ← length + i4
    let i5 ← i1 + 1#usize
    ok (cont (length1, i5))
  else ok (done length)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::form]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.form_loop0
  (self : link.Link) (i : Std.U64) (fields : Slice wire.Field)
  (quorum1 : quorum.Quorum) (length : Std.Usize) (i1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (length1, i2) => link.Link.form_loop0.body self i fields quorum1
      length1 i2)
    (length, i1)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::form]: loop body 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.form_loop1.body
  (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum)
  (i : Std.Usize) (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (fields : Slice wire.Field)
  (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  (quorum1 : quorum.Quorum) (i4 : Std.Usize)
  (message : secret.Secret (alloc.vec.Vec Std.U8))
  (listed : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.Usize)) ((secret.Secret (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let i5 := Slice.len fields
  if i4 < i5
  then
    let field1 ← Slice.index_usize fields i4
    let entry ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (secret.Secret
        (alloc.vec.Vec Std.U8))) data i4
    let b ← wire.Field.sends field1 quorum1 self.place
    let (message1, listed1) ←
      if b
      then
        do
        let v ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) entry
        let s2 := alloc.vec.Vec.deref v
        let message2 ←
          secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes
            message s2
        let r ← wire.Field.route field1
        let o1 ← link.tag_name r
        let message3 ←
          match o1 with
          | none => ok message2
          | some «name» =>
            if i2 = link.REPLAYS
            then ok message2
            else
              do
              let v1 ←
                secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) entry
              let s3 := alloc.vec.Vec.deref v1
              let tags ←
                link.Link.tags_out
                  {
                    line := l,
                    quorum := a,
                    place := i,
                    keys := a1,
                    rid := a2,
                    digest := a3,
                    round := i1,
                    run_keys := s,
                    seeds := s1,
                    mode := i2,
                    passed := i3,
                    deals := o
                  } field1 «name» s3
              let v2 ←
                secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) tags
              let s4 := alloc.vec.Vec.deref v2
              secret.SecretVec.extend_from_slice
                U8.Insts.ZeroizeDefaultIsZeroes message2 s4
        let r1 ← wire.Field.route field1
        let b1 ← link.is_listed r1
        let v1 ← if b1
                 then alloc.vec.Vec.push listed i4
                 else ok listed
        ok (message3, v1)
      else ok (message, listed)
    let i6 ← i4 + 1#usize
    ok (cont (i6, message1, listed1))
  else ok (done (message, listed))

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::form]: loop 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.form_loop1
  (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum)
  (i : Std.Usize) (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (fields : Slice wire.Field)
  (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8)))
  (quorum1 : quorum.Quorum) (i4 : Std.Usize)
  (message : secret.Secret (alloc.vec.Vec Std.U8))
  (listed : alloc.vec.Vec Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (i5, message1, listed1) => link.Link.form_loop1.body self l a i a1 a2
      a3 i1 s s1 i2 i3 o fields data quorum1 i5 message1 listed1)
    (i4, message, listed)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::form]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.form
  (self : link.Link) (fields : Slice wire.Field)
  (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec Std.U8))) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Std.Usize × (secret.Secret
    (alloc.vec.Vec Std.U8)))))
  := do
  let quorum1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let length ←
    link.Link.form_loop0 self self.mode fields quorum1 0#usize 0#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 length
  let message ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i := Slice.len fields
  let i1 := alloc.vec.Vec.len data
  massert (i = i1)
  let (message1, listed) ←
    link.Link.form_loop1 self self.line self.quorum self.place self.keys
      self.rid self.digest self.round self.run_keys self.seeds self.mode
      self.passed self.deals fields data quorum1 0#usize message
      (alloc.vec.Vec.new Std.Usize)
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) message1
  let i2 := alloc.vec.Vec.len v1
  massert (i2 = length)
  let (v2, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) message1
  let (v3, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v2
  let s := alloc.vec.Vec.deref listed
  let v4 ← link.take_listed data s
  ok (v3, v4)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::trade]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.trade_loop0.body
  (self : link.Link) (fields : alloc.vec.Vec wire.Field) (me : Std.Usize)
  (quorum1 : quorum.Quorum) («private» : alloc.vec.Vec wire.Vector)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec wire.Vector) × Std.Usize) (link.Link ×
    (alloc.vec.Vec wire.Vector)))
  := do
  let i1 := alloc.vec.Vec.len fields
  if i < i1
  then
    let private1 ←
      if self.mode != link.REPLAYS
      then
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) fields i
        let v ← wire.Field.private_in f quorum1 me
        let s := alloc.vec.Vec.deref v
        alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone
          «private» s
      else
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) fields i
        let r ← wire.Field.route f
        let b ← link.is_echo r
        if b
        then ok «private»
        else
          let f1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              wire.Field) fields i
          let v ← wire.Field.private_in f1 quorum1 me
          let s := alloc.vec.Vec.deref v
          alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone
            «private» s
    let i2 ← i + 1#usize
    ok (cont (private1, i2))
  else ok (done (self, «private»))

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::trade]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.trade_loop0
  (self : link.Link) (fields : alloc.vec.Vec wire.Field) (me : Std.Usize)
  (quorum1 : quorum.Quorum) («private» : alloc.vec.Vec wire.Vector)
  (i : Std.Usize) :
  Result (link.Link × (alloc.vec.Vec wire.Vector))
  := do
  loop
    (fun (private1, i1) => link.Link.trade_loop0.body self fields me quorum1
      private1 i1)
    («private», i)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::trade]: loop body 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.trade_loop1.body
  (me : Std.Usize)
  (listed : alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8))))
  (received : link.received.Received) (agree : Bool) (k : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i := alloc.vec.Vec.len listed
  if k < i
  then
    let agree1 : Bool ←
      if agree
      then
        do
        let (i1, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × (secret.Secret (alloc.vec.Vec Std.U8)))) listed k
        let s ← link.received.Received.entry received i1 me
        let (_, s1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × (secret.Secret (alloc.vec.Vec Std.U8)))) listed k
        let v ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) s1
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U8) v ()
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s2
      else ok false
    let k1 ← k + 1#usize
    ok (cont (agree1, k1))
  else ok (done agree)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::trade]: loop 1:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.trade_loop1
  (me : Std.Usize)
  (listed : alloc.vec.Vec (Std.Usize × (secret.Secret (alloc.vec.Vec Std.U8))))
  (received : link.received.Received) (agree : Bool) (k : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (agree1, k1) => link.Link.trade_loop1.body me listed received agree1
      k1)
    (agree, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::trade]: loop body 2:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.trade_loop2.body
  (received : link.received.Received) (self : link.Link) (k : Std.Usize) :
  Result (ControlFlow (link.Link × Std.Usize) ((core.result.Result
    link.received.Received End) × link.Link))
  := do
  let i ← link.received.Received.count received
  if k < i
  then
    let (r, self1) ← link.Link.test_tags self received k
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let k1 ← k + 1#usize
      ok (cont (self1, k1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.received.Received (core.convert.FromSame End) residual
      ok (done (r1, self1))
  else ok (done (core.result.Result.Ok received, self))

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::trade]: loop 2:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.trade_loop2
  (self : link.Link) (received : link.received.Received) (k : Std.Usize) :
  Result ((core.result.Result link.received.Received End) × link.Link)
  := do
  loop
    (fun (self1, k1) => link.Link.trade_loop2.body received self1 k1)
    (self, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::trade]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.trade
  (self : link.Link) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.received.Received End) × link.Link)
  := do
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
  let quorum2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
  let s := alloc.vec.Vec.deref fields
  let v ← link.entries data
  let (message, listed) ← link.Link.form self s v
  let s1 := alloc.vec.Vec.deref fields
  let s2 ← wire.senders s1
  let sending ← quorum.Quorum.places quorum2 s2
  let sent ←
    if sending.start <= self.place
    then if self.place < sending.end
         then ok (some message)
         else ok none
    else ok none
  let (r, self1) ← link.Link.wait self sent
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (self2, «private») ←
      link.Link.trade_loop0 self1 fields self.place quorum2 (alloc.vec.Vec.new
        wire.Vector) 0#usize
    let s3 := alloc.vec.Vec.deref fields
    let v1 ← wire.common_form s3 quorum2
    let s4 := alloc.vec.Vec.deref v1
    let v2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global val.common
    let s5 := alloc.vec.Vec.deref v2
    let b ← wire.fits s4 s5
    let b1 : Bool ←
      if b
      then
        let s6 := alloc.vec.Vec.deref «private»
        let s7 := alloc.vec.Vec.deref val.private
        wire.fits s6 s7
      else ok false
    let r1 ← link.in_range b1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a ←
        alloc.sync.Arc.Insts.CoreCloneClone.clone
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone self2.quorum
      let received ← link.received.Received.at fields val self.place a
      let agree ← link.Link.trade_loop1 self.place listed received true 0#usize
      let r2 ← check Test.OwnEntry agree
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if self2.mode != link.REPLAYS
        then link.Link.trade_loop2 self2 received 0#usize
        else ok (core.result.Result.Ok received, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.received.Received (core.convert.FromSame End) residual
        ok (r3, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.received.Received (core.convert.FromSame End) residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.received.Received (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::exchange]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.exchange
  (self : link.Link) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.received.Received End) × link.Link)
  := do
  let (r, self1) ← link.Link.trade self fields data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← link.received.Received.digest val self1.digest
    let i ← self1.round + 1#usize
    ok (core.result.Result.Ok val, { self1 with digest := a, round := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.received.Received (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::engine::padded]: loop body 0:
    Source: 'moulin/majority-full/src/engine/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.padded_loop.body
  (weight : field.Fp) (values : secret.Secret (alloc.vec.Vec field.Fp))
  (k : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec field.Fp)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) values
  let i := alloc.vec.Vec.len v
  if k < i
  then
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 k
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f weight
    let (v2, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v2 k
    let k1 ← k + 1#usize
    let v3 := index_mut_back f1
    let values1 := deref_mut_back v3
    ok (cont (values1, k1))
  else ok (done values)

/-- [moulin_majority_full::engine::padded]: loop 0:
    Source: 'moulin/majority-full/src/engine/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.padded_loop
  (values : secret.Secret (alloc.vec.Vec field.Fp)) (weight : field.Fp)
  (k : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (values1, k1) => engine.padded_loop.body weight values1 k1)
    (values, k)

/-- [moulin_majority_full::engine::padded]:
    Source: 'moulin/majority-full/src/engine/mod.rs' -/
def _root_.moulin_majority_full.engine.padded
  (link1 : link.Link) (values : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let weight ←
    quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar q
      quorum.Side.Dealers link1.place
  let values1 ← engine.padded_loop values weight 0#usize
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    link.Link.pad_run field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "show pad") link1.round quorum.Side.Dealers s
  let v1 := deref_mut_back1 s1
  let values2 := deref_mut_back v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) values2
  let s2 := alloc.vec.Vec.deref v2
  wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s2

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::deals]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.impl.deals
  (self : link.Link) :
  Result (Option (alloc.sync.Arc packed.deal.PackedDeals))
  := do
  core.option.Option.Insts.CoreCloneClone.clone
    (alloc.sync.Arc.Insts.CoreCloneClone packed.deal.PackedDeals
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone) self.deals

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::note]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.note
  (self : link.Link) (check1 : Std.U32) (outcome : core.result.Result Unit End)
  :
  Result ((core.result.Result Unit End) × link.Link)
  := do
  let b ← core.result.Result.is_ok outcome
  let i ← lift (UScalar.cast_fromBool .U64 b)
  let i1 ← core.hint.black_box i
  let i2 ← i1 <<< check1
  let i3 ← lift (self.passed ||| i2)
  ok (outcome, { self with passed := i3 })

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::party]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.party (self : link.Link) : Result Std.U8 := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  quorum.Quorum.point q self.place

/-- [moulin_majority_full::link::block]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.block
  (keys : Slice Std.U8) (k : Std.Usize) : Result (Slice Std.U8) := do
  let i := Slice.len keys
  let i1 ← link.RUN_KEY * k
  let i2 ← i - i1
  let «end» ←
    if i2 < link.RUN_KEY
    then ok (Slice.len keys)
    else do
         let i3 ← k + 1#usize
         link.RUN_KEY * i3
  let i3 ← link.RUN_KEY * k
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) keys { start := i3, «end» }

/-- [moulin_majority_full::link::key_hashes]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.key_hashes_loop.body
  (rid : Array Std.U8 64#usize) (quorum1 : quorum.Quorum) (place : Std.Usize)
  (keys : Slice Std.U8) (partners : alloc.vec.Vec Std.Usize)
  (hashes : alloc.vec.Vec Std.U8) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) (alloc.vec.Vec
    Std.U8))
  := do
  let i := alloc.vec.Vec.len partners
  if k < i
  then
    let i1 ← link.RUN_KEY * k
    let i2 := Slice.len keys
    if i1 < i2
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          partners k
      let a ← link.lower_first place i3
      let low ← Array.index_usize a 0#usize
      let high ← Array.index_usize a 1#usize
      let s ← link.block keys k
      let s1 ← lift (Array.to_slice rid)
      let a1 ← quorum.Quorum.wide quorum1 low
      let s2 ← lift (Array.to_slice a1)
      let a2 ← quorum.Quorum.wide quorum1 high
      let s3 ← lift (Array.to_slice a2)
      let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
      let s5 ← hash.g_under s (Rust.toStr "key") s4
      let (told, _) ← hash.Stream.bytes 192#usize s5
      let s6 ← lift (Array.to_slice told)
      let hashes1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hashes s6
      let k1 ← k + 1#usize
      ok (cont (hashes1, k1))
    else ok (done hashes)
  else ok (done hashes)

/-- [moulin_majority_full::link::key_hashes]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.key_hashes_loop
  (rid : Array Std.U8 64#usize) (quorum1 : quorum.Quorum) (place : Std.Usize)
  (keys : Slice Std.U8) (partners : alloc.vec.Vec Std.Usize)
  (hashes : alloc.vec.Vec Std.U8) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (hashes1, k1) => link.key_hashes_loop.body rid quorum1 place keys
      partners hashes1 k1)
    (hashes, k)

/-- [moulin_majority_full::link::key_hashes]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.key_hashes
  (rid : Array Std.U8 64#usize) (quorum1 : quorum.Quorum) (place : Std.Usize)
  (keys : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let partners ← quorum.Quorum.partners quorum1 place
  let i := Slice.len keys
  let i1 ← link.TOLD * i
  let i2 ← i1 / link.RUN_KEY
  let hashes := alloc.vec.Vec.with_capacity Std.U8 i2
  link.key_hashes_loop rid quorum1 place keys partners hashes 0#usize

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::key_hashes]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.key_hashes
  (self : link.Link) : Result (alloc.vec.Vec Std.U8) := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let s ← link.Link.own_run_keys self
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  link.key_hashes self.rid q self.place s1

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::stream_of_two]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.stream_of_two
  (self : link.Link) (label : Str) (i : Std.Usize) (j : Std.Usize)
  (more : Slice Std.U8) (last : Slice Std.U8) :
  Result hash.Stream
  := do
  let other ← if i = self.place
              then ok j
              else ok i
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let first ← quorum.Quorum.wide q i
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let second ← quorum.Quorum.wide q1 j
  let s ← link.Link.run_key self other
  let s1 ← lift (Array.to_slice first)
  let s2 ← lift (Array.to_slice second)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, more, last ]))
  hash.g_under s label s3

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::open]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.open
  (self : link.Link) (task1 : task.Task) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.received.Received End) × link.Link)
  := do
  let (r, self1) ← link.Link.trade self fields data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← link.received.Received.common val 0#usize
    let a ← task.Task.rid task1 s
    let a1 ← link.received.Received.digest val a
    ok (core.result.Result.Ok val,
      { self1 with rid := a, digest := a1, round := 2#usize })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.received.Received (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::link::CLOSED]
    Source: 'moulin/majority-full/src/link.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.link.CLOSED : Std.U64 := 0#u64

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::may_disclose]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.may_disclose
  (self : link.Link) (seeds : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result link.Link
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let b ← task.Kind.is_batch q.kind
  massert b
  massert (self.round = 2#usize)
  if self.mode = link.CLOSED
  then ok { self with seeds, mode := link.DISCLOSES }
  else ok { self with seeds }

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::key_run]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.key_run_loop.body
  (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (partners : alloc.vec.Vec Std.Usize)
  (keys : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let i4 := alloc.vec.Vec.len partners
  if k < i4
  then
    let other ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let a4 ← link.lower_first i other
    let low ← Array.index_usize a4 0#usize
    let high ← Array.index_usize a4 1#usize
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let low1 ← quorum.Quorum.part q low
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let high1 ← quorum.Quorum.part q1 high
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) keys
    let i5 ← link.RUN_KEY * other
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i5 }
    let (key1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s2
        { «end» := link.RUN_KEY }
    let s3 ←
      link.Link.key
        {
          line := l,
          quorum := a,
          place := i,
          keys := a1,
          rid := a2,
          digest := a3,
          round := i1,
          run_keys := s,
          seeds := s1,
          mode := i2,
          passed := i3,
          deals := o
        } other
    let s4 ← lift (Array.to_slice a2)
    let s5 := alloc.vec.Vec.deref low1
    let s6 := alloc.vec.Vec.deref high1
    let s7 ← lift (Array.to_slice (Array.make 3#usize [ s4, s5, s6 ]))
    let s8 ← hash.prf s3 (Rust.toStr "run") s7
    let (_, key2) ← hash.Stream.fill s8 key1
    let k1 ← k + 1#usize
    let s9 := index_mut_back1 key2
    let v1 := index_mut_back s9
    let keys1 := deref_mut_back v1
    ok (cont (keys1, k1))
  else ok (done keys)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::key_run]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.key_run_loop
  (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (keys : secret.Secret (alloc.vec.Vec Std.U8))
  (partners : alloc.vec.Vec Std.Usize) (k : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (keys1, k1) => link.Link.key_run_loop.body l a i a1 a2 a3 i1 s s1 i2
      i3 o partners keys1 k1)
    (keys, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::key_run]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.key_run (self : link.Link) : Result link.Link := do
  if self.mode = link.REPLAYS
  then ok self
  else
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let i ← quorum.Quorum.len q
    let i1 ← link.RUN_KEY * i
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
    let keys ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let partners ← quorum.Quorum.partners q1 self.place
    let keys1 ←
      link.Link.key_run_loop self.line self.quorum self.place self.keys
        self.rid self.digest self.round self.run_keys self.seeds self.mode
        self.passed self.deals keys partners 0#usize
    ok { self with run_keys := keys1 }

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::base]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.base (self : link.Link) : Result link.Base := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.keys
  ok
    {
      quorum := a,
      place := self.place,
      keys := a1,
      rid := self.rid,
      digest := self.digest
    }

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::last]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.last
  (self : link.Link) (fields : Slice wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← link.entries data
  let (v1, _) ← link.Link.form self fields v
  ok v1

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::close]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.close
  (self : link.Link) : Result ((core.result.Result Unit End) × link.Link) := do
  if self.mode = link.REPLAYS
  then ok (core.result.Result.Err End.NoRun, self)
  else
    let s ←
      secret.Secret.Insts.CoreDefaultDefault.default
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes)
    let s1 ←
      secret.Secret.Insts.CoreDefaultDefault.default
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes)
    let committed ←
      core.hint.black_box
        { self with run_keys := s, seeds := s1, mode := link.CLOSED }
    let b : Bool ←
      if committed.mode = link.CLOSED
      then
        do
        let v ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) committed.run_keys
        let b1 ← alloc.vec.Vec.is_empty Global v
        if b1
        then
          let v1 ←
            secret.Secret.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) committed.seeds
          alloc.vec.Vec.is_empty Global v1
        else ok false
      else ok false
    guard.hold b
    ok (core.result.Result.Ok (),
      { self with run_keys := s, seeds := s1, mode := link.CLOSED })

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::commit_last]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.commit_last
  (self : link.Link) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) End) × link.Link)
  := do
  let (r, self1) ← link.Link.close self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
    let v ← packed.commit.committed q
    let s := alloc.vec.Vec.deref v
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ]
        : Array (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let v1 ← link.Link.last self1 s ret
    ok (core.result.Result.Ok v1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::committed_tags]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.committed_tags_loop.body
  (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (received : link.received.Received) (before : Array Std.U8 64#usize)
  (senders : alloc.vec.Vec Std.Usize) (own : alloc.vec.Vec Std.U8) (all : Bool)
  (k : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i4 := alloc.vec.Vec.len senders
  if k < i4
  then
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        senders k
    let s2 ←
      link.Link.key
        {
          line := l,
          quorum := a,
          place := i,
          keys := a1,
          rid := a2,
          digest := a3,
          round := i1,
          run_keys := s,
          seeds := s1,
          mode := i2,
          passed := i3,
          deals := o
        } i5
    let v ← wire.Name.bytes wire.Name.Committed
    let s3 := alloc.vec.Vec.deref v
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let v1 ← quorum.Quorum.part q i5
    let s4 := alloc.vec.Vec.deref v1
    let s5 := alloc.vec.Vec.deref own
    let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a4 ← link.tag_of s2 s3 s4 s5 before s6
    let s7 ← lift (Array.to_slice a4)
    let s8 ← link.received.Received.tag received 0#usize k
    let b ← link.same s7 s8
    let k1 ← k + 1#usize
    ok (cont (all && b, k1))
  else ok (done all)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::committed_tags]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.committed_tags_loop
  (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (received : link.received.Received) (before : Array Std.U8 64#usize)
  (senders : alloc.vec.Vec Std.Usize) (own : alloc.vec.Vec Std.U8) (all : Bool)
  (k : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (all1, k1) => link.Link.committed_tags_loop.body l a i a1 a2 a3 i1 s
      s1 i2 i3 o received before senders own all1 k1)
    (all, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::committed_tags]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.committed_tags
  (self : link.Link) (received : link.received.Received)
  (before : Array Std.U8 64#usize) :
  Result Bool
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let f ← link.received.Received.field received 0#usize
  let r ← quorum.Quorum.places q f.from
  let senders ← link.others r self.place
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let own ← quorum.Quorum.part q1 self.place
  link.Link.committed_tags_loop self.line self.quorum self.place self.keys
    self.rid self.digest self.round self.run_keys self.seeds self.mode
    self.passed self.deals received before senders own true 0#usize

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::commit]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.commit
  (self : link.Link) : Result ((core.result.Result Unit End) × link.Link) := do
  let (r, self1) ← link.Link.close self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
    let v ← packed.commit.committed q
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ]
        : Array (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (r1, self2) ← link.Link.exchange self1 v ret
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let tagged ← link.Link.committed_tags self2 val self1.digest
      guard.hold tagged
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self2.quorum
      let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq q1.kind task.Kind.Packed
      if b
      then
        let q2 ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self2.quorum
        let q3 ← packed.commit.kept q2
        let a ← alloc.sync.Arc.new q3
        ok (core.result.Result.Ok (), { self2 with quorum := a })
      else ok (core.result.Result.Ok (), self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::pad]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.pad
  {F : Type} (fieldScalarInst : field.Scalar F) (self : link.Link)
  (values : Slice F) :
  Result (Slice F)
  := do
  let i ← fieldScalarInst.MODULUS
  let a ← lift (core.num.U64.to_le_bytes i)
  link.Link.add_pad fieldScalarInst self quorum.Side.Old values (Rust.toStr "pad")
    (link.Pad.Pair a)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::owes]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.owes_loop.body
  (checks : Slice Std.U32) (owed : Std.U64) (k : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  let i := Slice.len checks
  if k < i
  then
    let i1 ← Slice.index_usize checks k
    let i2 ← 1#u64 <<< i1
    let owed1 ← lift (owed ||| i2)
    let k1 ← k + 1#usize
    ok (cont (owed1, k1))
  else ok (done owed)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::owes]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.owes_loop
  (checks : Slice Std.U32) (owed : Std.U64) (k : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (owed1, k1) => link.Link.owes_loop.body checks owed1 k1)
    (owed, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::owes]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.owes
  (self : link.Link) (checks : Slice Std.U32) :
  Result (core.result.Result Unit End)
  := do
  let owed ← link.Link.owes_loop checks 0#u64 0#usize
  let i ← core.hint.black_box self.passed
  if i = owed
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err End.Source)

/-- [moulin_majority_full::link::{impl core::clone::Clone for moulin_majority_full::link::Reply}::clone]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Reply.Insts.CoreCloneClone.clone
  (self : link.Reply) : Result link.Reply := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.common
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.private
  let i ← lift (core.clone.impls.CloneUsize.clone self.round)
  ok { common := a, «private» := v, round := i }

/-- Trait implementation: [moulin_majority_full::link::{impl core::clone::Clone for moulin_majority_full::link::Reply}]
    Source: 'moulin/majority-full/src/link.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.Reply.Insts.CoreCloneClone : core.clone.Clone link.Reply := {
  clone := link.Reply.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::link::{impl core::default::Default for moulin_majority_full::link::Reply}]
    Source: 'moulin/majority-full/src/link.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.Reply.Insts.CoreDefaultDefault : core.default.Default link.Reply := {
  default := link.Reply.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority_full::link::placed]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.placed_loop.body
  (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (v : alloc.vec.Vec Std.U8) (count : Std.Usize)
  (placed : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  if k < count
  then
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v k
    let party ← lift (UScalar.cast .Usize i)
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) placed
    let i1 ← link.PAIR_KEY * k
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i1 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := link.PAIR_KEY }
    let s2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global keys
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s2
    let i2 ← party - 1#usize
    let i3 ← link.PAIR_KEY * i2
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := i3 }
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s3
        { «end» := link.PAIR_KEY }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s4
    let k1 ← k + 1#usize
    let s6 := index_mut_back1 s5
    let v3 := index_mut_back s6
    let placed1 := deref_mut_back v3
    ok (cont (placed1, k1))
  else ok (done placed)

/-- [moulin_majority_full::link::placed]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.placed_loop
  (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (v : alloc.vec.Vec Std.U8) (placed : secret.Secret (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (k : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (placed1, k1) => link.placed_loop.body keys v count placed1 k1)
    (placed, k)

/-- [moulin_majority_full::link::placed]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.placed
  (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (quorum1 : quorum.Quorum) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i ← quorum.Quorum.len quorum1
  let i1 ← link.PAIR_KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let placed ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := alloc.vec.Vec.len quorum1.old
  let i3 ← quorum.Quorum.len quorum1
  let count ←
    if i2 < i3
    then ok (alloc.vec.Vec.len quorum1.old)
    else quorum.Quorum.len quorum1
  link.placed_loop keys quorum1.old placed count 0#usize

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::new]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.new
  (line : link.line.Line) (quorum1 : alloc.sync.Arc quorum.Quorum)
  (place : Std.Usize)
  (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8))) :
  Result link.Link
  := do
  let (run_keys, seeds) ←
    Pair.Insts.CoreDefaultDefault.default
      (secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes)) (secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes))
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  ok
    {
      line,
      quorum := quorum1,
      place,
      keys,
      rid := a,
      digest := a1,
      round := 1#usize,
      run_keys,
      seeds,
      mode := link.CLOSED,
      passed := 0#u64,
      deals := none
    }

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::replaying]: loop body 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.replaying_loop.body
  (disclosed : Slice Std.U8) (partners : alloc.vec.Vec Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len partners
  if k < i
  then
    let i1 ← link.RUN_KEY * k
    let i2 := Slice.len disclosed
    if i1 < i2
    then
      let (v, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) s
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          partners k
      let i4 ← link.RUN_KEY * i3
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v { start := i4 }
      let (s2, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s1
          { «end» := link.RUN_KEY }
      let s3 ← link.block disclosed k
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
      let k1 ← k + 1#usize
      let s5 := index_mut_back1 s4
      let v1 := index_mut_back s5
      let s6 := deref_mut_back v1
      ok (cont (s6, k1))
    else ok (done s)
  else ok (done s)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::replaying]: loop 0:
    Source: 'moulin/majority-full/src/link.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.replaying_loop
  (disclosed : Slice Std.U8) (s : secret.Secret (alloc.vec.Vec Std.U8))
  (partners : alloc.vec.Vec Std.Usize) (k : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (s1, k1) => link.Link.replaying_loop.body disclosed partners s1 k1)
    (s, k)

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::replaying]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.replaying
  (line : link.line.Line) (quorum1 : alloc.sync.Arc quorum.Quorum)
  (place : Std.Usize) (disclosed : Slice Std.U8)
  (deals : Option (alloc.sync.Arc packed.deal.PackedDeals)) :
  Result link.Link
  := do
  let a ←
    alloc.sync.Arc.Insts.CoreDefaultDefault.default
      (secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes))
  let l ← link.Link.new line quorum1 place a
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global l.quorum
  let i ← quorum.Quorum.len q
  let i1 ← link.RUN_KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let s ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global l.quorum
  let partners ← quorum.Quorum.partners q1 place
  let s1 ← link.Link.replaying_loop disclosed s partners 0#usize
  ok { l with run_keys := s1, mode := link.REPLAYS, deals }

/-- [moulin_majority_full::link::{moulin_majority_full::link::Link}::drop_run_keys]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Link.drop_run_keys (self : link.Link) : Result link.Link := do
  let s ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes)
  ok { self with run_keys := s }

/-- [moulin_majority_full::link::{impl core::clone::Clone for moulin_majority_full::link::Base}::clone]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Base.Insts.CoreCloneClone.clone
  (self : link.Base) : Result link.Base := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
  let i ← lift (core.clone.impls.CloneUsize.clone self.place)
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.keys
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.rid
  let a3 ← core.array.CloneArray.clone core.clone.CloneU8 self.digest
  ok { quorum := a, place := i, keys := a1, rid := a2, digest := a3 }

/-- Trait implementation: [moulin_majority_full::link::{impl core::clone::Clone for moulin_majority_full::link::Base}]
    Source: 'moulin/majority-full/src/link.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.Base.Insts.CoreCloneClone : core.clone.Clone link.Base := {
  clone := link.Base.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::link::{moulin_majority_full::link::Base}::signing]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Base.signing
  (self : link.Base) (attempts : Slice Std.U8) (message : Slice Std.U8) :
  Result link.Base
  := do
  let s ← lift (Array.to_slice self.digest)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, attempts, message ]))
  let digest ← hash.hash (Rust.toStr "sign") s1
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.keys
  ok { self with quorum := a, keys := a1, digest }

/-- [moulin_majority_full::link::{moulin_majority_full::link::Base}::link]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Base.link
  (self : link.Base) (line : link.line.Line) : Result link.Link := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.keys
  let l ← link.Link.new line a self.place a1
  ok { l with rid := self.rid, digest := self.digest }

end moulin_majority_full
