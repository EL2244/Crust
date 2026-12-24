-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedGroups.Types
import Rust.RimeEarnedGroups.Funs.GroupsDescribe
import Rust.RimeEarnedGroups.Funs.GroupsPoints
import Rust.RimeEarnedGroups.Funs.GroupsRecord
import Rust.RimeEarnedGroups.Funs.GroupsStore
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::public::secret]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.secret
  (N : Std.Usize) (x : mldsa.keccak.Xof) :
  Result (capped.wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← mldsa.keccak.Xof.finish x
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a1 := index_mut_back s2
  ok a1

/-- [rime_earned::groups::public::CONTEXT]
    Source: 'rime-earned/src/groups/public.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.public.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 99#u8, 101#u8, 114#u8,
      116#u8, 105#u8, 102#u8, 121#u8
      ])

/-- [rime_earned::groups::public::OF_RUN]
    Source: 'rime-earned/src/groups/public.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.public.OF_RUN : Std.U8 := 1#u8

/-- [rime_earned::groups::public::PACKED]
    Source: 'rime-earned/src/groups/public.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.public.PACKED : Std.Usize := 736#usize

/-- [rime_earned::groups::public::NAMES]
    Source: 'rime-earned/src/groups/public.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.public.NAMES : Std.Usize := 288#usize

/-- [rime_earned::groups::public::{rime_earned::groups::public::Reader}::take]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Reader.take
  (self : groups.public.Reader) (b : Slice Std.U8) (len : Std.Usize) :
  Result ((Slice Std.U8) × groups.public.Reader)
  := do
  let i ← self.at + len
  let i1 ← i - len
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := i1, «end» := i }
  ok (s, { «at» := i })

/-- [rime_earned::groups::public::number]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.number (i : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i1 ← lift (UScalar.cast .U16 i)
  ok (core.num.U16.to_le_bytes i1)

/-- [rime_earned::groups::public::named]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.named (set : Std.U32) : Result (Array Std.U8 8#usize) := do
  let i ← lift (core.convert.num.FromU64U32.from set)
  ok (core.num.U64.to_le_bytes i)

/-- [rime_earned::groups::public::keyed]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.keyed
  (label : Slice Std.U8) («name» : Array Std.U8 64#usize) («from» : Std.Usize)
  («to» : Std.Usize) (more : Slice Std.U8) (ct1 : Slice Std.U8)
  (ss : Array Std.U8 32#usize) :
  Result mldsa.keccak.Xof
  := do
  let x ← groups.draw.hk label
  let s ← lift (Array.to_slice «name»)
  let x1 ← mldsa.keccak.Xof.with x s
  let a ← groups.public.number «from»
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let a1 ← groups.public.number «to»
  let s2 ← lift (Array.to_slice a1)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  let x4 ← mldsa.keccak.Xof.with x3 more
  let x5 ← mldsa.keccak.Xof.with x4 ct1
  let s3 ← lift (Array.to_slice ss)
  mldsa.keccak.Xof.with x5 s3

/-- [rime_earned::groups::public::dealer]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.dealer
  (n : Std.Usize) (set : Std.U32) : Result Std.Usize := do
  let members ← groups.sets.members set
  let i ← groups.sets.all n
  let i1 ← groups.sets.rank i set
  let i2 := alloc.vec.Vec.len members
  let i3 ← i1 % i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) members
    i3

/-- [rime_earned::groups::public::for_runs]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.for_runs
  (description : Slice Std.U8) :
  Result (core.result.Result groups.describe.Description Abort)
  := do
  let r ← groups.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val.dealt
    then ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.describe.Description (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::public::derives]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.derives
  (d : groups.describe.Description) (i : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let i1 ← groups.class.Class.n d.class
  let i2 ← j + i1
  let i3 ← i2 - i
  let i4 ← groups.class.Class.n d.class
  let i5 ← i3 % i4
  let i6 ← groups.class.Class.t d.class
  ok (i5 < i6)

/-- [rime_earned::groups::public::sent_len]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.sent_len
  (d : groups.describe.Description) (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let b ← groups.public.derives d i j
  if b
  then ok 0#usize
  else let i1 ← groups.class.Class.l d.class
       groups.points.SHORT * i1

/-- [rime_earned::groups::public::opening_len]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.opening_len
  (d : groups.describe.Description) : Result Std.Usize := do
  let i ← params.Row.k2 d.class.row
  let i1 ← groups.public.PACKED * i
  i1 + 32#usize

/-- [rime_earned::groups::public::record_len]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.record_len
  (d : groups.describe.Description) : Result Std.Usize := do
  let i ← params.Row.k2 d.class.row
  let i1 ← groups.public.PACKED * i
  groups.public.NAMES + i1

/-- [rime_earned::groups::public::coin]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.coin
  (d : groups.describe.Description) (j : Std.Usize) (coin : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
  let x ← groups.draw.hk s
  let s1 ← lift (Array.to_slice d.did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← groups.public.number j
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 coin
  mldsa.keccak.Xof.digest64 x3

/-- [rime_earned::groups::public::view]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.view
  (d : groups.describe.Description) (listed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 118#u8, 105#u8, 101#u8, 119#u8 ]))
  let x ← groups.draw.hk s
  let s1 ← lift (Array.to_slice d.did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 listed
  mldsa.keccak.Xof.digest64 x2

/-- [rime_earned::groups::public::commitment]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.commitment
  (sid : Array Std.U8 64#usize) (j : Std.Usize) (opening : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
  let x ← groups.draw.hk s
  let s1 ← lift (Array.to_slice sid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← groups.public.number j
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 opening
  mldsa.keccak.Xof.digest64 x3

/-- [rime_earned::groups::public::coins_open]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.coins_open_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (listed : Slice Std.U8)
  (coins : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (fine : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some j =>
    let i ← 64#usize * j
    let i1 ← 64#usize * j
    let i2 ← i1 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) coins { start := i, «end» := i2 }
    let a1 ←
      groups.public.coin { bytes := v, «class» := c, did := a, dealt := b } j s
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let i3 ← 64#usize * j
    let i4 ← 64#usize * j
    let i5 ← i4 + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) listed { start := i3, «end» := i5 }
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    ok (cont (iter1, fine && b1))

/-- [rime_earned::groups::public::coins_open]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.coins_open_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (listed : Slice Std.U8) (coins : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => groups.public.coins_open_loop.body v c a b listed
      coins iter1 fine1)
    (iter, fine)

/-- [rime_earned::groups::public::coins_open]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.coins_open
  (d : groups.describe.Description) (listed : Slice Std.U8)
  (coins : Slice Std.U8) :
  Result Bool
  := do
  let i ← groups.class.Class.n d.class
  groups.public.coins_open_loop { start := 0#usize, «end» := i } d.bytes
    d.class d.did d.dealt listed coins true

/-- [rime_earned::groups::public::toss]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.toss
  (d : groups.describe.Description) (sid : Array Std.U8 64#usize)
  (coins : Slice Std.U8) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 116#u8, 111#u8, 115#u8, 115#u8 ]))
  let x ← groups.draw.hk s
  let s1 ← lift (Array.to_slice sid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 coins
  let stream ← mldsa.keccak.Xof.finish x2
  let rho := Array.repeat 32#usize 0#u8
  let salt := Array.repeat 64#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let (stream1, s3) ← mldsa.keccak.Stream.squeeze stream s2
  let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut salt)
  let (_, s5) ← mldsa.keccak.Stream.squeeze stream1 s4
  let rho1 := to_slice_mut_back s3
  let a ← rows.matrix_seed d.class.row rho1
  let salt1 := to_slice_mut_back1 s5
  ok (a, salt1)

/-- [rime_earned::groups::public::pack]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.pack_loop.body
  (x : Slice (Array Std.U32 256#usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize x j
    let i ← groups.public.PACKED * j
    let i1 ← «at» + i
    let out1 ← mldsa.encode.pack a 23#u32 out i1
    ok (cont (iter1, out1))

/-- [rime_earned::groups::public::pack]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.pack_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (out : Slice Std.U8) («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => groups.public.pack_loop.body x «at» iter1 out1)
    (iter, out)

/-- [rime_earned::groups::public::pack]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.pack
  (x : Slice (Array Std.U32 256#usize)) (out : Slice Std.U8) («at» : Std.Usize)
  :
  Result (Slice Std.U8)
  := do
  let i := Slice.len x
  groups.public.pack_loop { start := 0#usize, «end» := i } x out «at»

/-- [rime_earned::groups::public::unpack]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.unpack_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← groups.public.PACKED * j
    let i1 ← «at» + i
    let a ← mldsa.encode.unpack b i1 23#u32
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [rime_earned::groups::public::unpack]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => groups.public.unpack_loop.body b «at» iter1 out1)
    (iter, out)

/-- [rime_earned::groups::public::unpack]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.unpack
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) count
  groups.public.unpack_loop { start := 0#usize, «end» := count } b «at» out

/-- [rime_earned::groups::public::add_opening]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.add_opening_loop.body
  (image : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some r =>
    let (a, index_mut_back) ← Slice.index_mut_usize t r
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) image r
    let a2 ← mldsa.ring.add_assign a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_earned::groups::public::add_opening]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.add_opening_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (image : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => groups.public.add_opening_loop.body image iter1 t1)
    (iter, t)

/-- [rime_earned::groups::public::add_opening]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.add_opening
  (sid : Array Std.U8 64#usize) (j : Std.Usize) (com : Slice Std.U8)
  (op : Slice Std.U8) (t : Slice (Array Std.U32 256#usize)) :
  Result (Bool × (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len t
  let image ← groups.public.unpack op 0#usize i
  let a ← groups.public.commitment sid j op
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s com
  let fine : Bool ←
    if b
    then
      let s1 := alloc.vec.Vec.deref image
      let i1 := Slice.len t
      mldsa.verify.reduced s1 i1
    else ok false
  if fine
  then
    let i1 := Slice.len t
    let t1 ←
      groups.public.add_opening_loop { start := 0#usize, «end» := i1 } t image
    ok (true, t1)
  else ok (false, t)

/-- [rime_earned::groups::public::record]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.record_loop.body
  (sid : Array Std.U8 64#usize) (listed : Slice Std.U8)
  (openings : Slice Std.U8) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × Bool) ((alloc.vec.Vec (Array Std.U32 256#usize)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, fine))
  | some j =>
    let i ← 64#usize * j
    let i1 ← 64#usize * j
    let i2 ← i1 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) listed { start := i, «end» := i2 }
    let i3 ← len * j
    let i4 ← j + 1#usize
    let i5 ← len * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) openings { start := i3, «end» := i5 }
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let (b, s3) ← groups.public.add_opening sid j s s1 s2
    let t1 := deref_mut_back s3
    ok (cont (iter1, t1, fine && b))

/-- [rime_earned::groups::public::record]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.record_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (listed : Slice Std.U8) (openings : Slice Std.U8) (len : Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) (fine : Bool) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, t1, fine1) => groups.public.record_loop.body sid listed
      openings len iter1 t1 fine1)
    (iter, t, fine)

/-- [rime_earned::groups::public::record]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.record
  (d : groups.describe.Description) (sid : Array Std.U8 64#usize)
  (rho : Array Std.U8 32#usize) (salt : Array Std.U8 64#usize)
  (listed : Slice Std.U8) (openings : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let len ← groups.public.opening_len d
  let a := Array.repeat 256#usize 0#u32
  let i ← params.Row.k2 d.class.row
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 := Slice.len openings
  let i2 ← groups.class.Class.n d.class
  let i3 ← len * i2
  if i1 != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 ← groups.class.Class.n d.class
    let (t1, fine) ←
      groups.public.record_loop { start := 0#usize, «end» := i4 } sid listed
        openings len t true
    if fine
    then
      let s ←
        lift (Array.to_slice
          (Array.make 4#usize [ 108#u8, 105#u8, 115#u8, 116#u8 ]))
      let x ← groups.draw.hk s
      let s1 ← lift (Array.to_slice sid)
      let x1 ← mldsa.keccak.Xof.with x s1
      let x2 ← mldsa.keccak.Xof.with x1 listed
      let lst ← mldsa.keccak.Xof.digest64 x2
      let s2 ← lift (Array.to_slice d.did)
      let s3 ← lift (Array.to_slice sid)
      let v ← pack.join s2 s3
      let s4 := alloc.vec.Vec.deref v
      let s5 ← lift (Array.to_slice lst)
      let v1 ← pack.join s4 s5
      let s6 := alloc.vec.Vec.deref v1
      let s7 ← lift (Array.to_slice salt)
      let v2 ← pack.join s6 s7
      let s8 := alloc.vec.Vec.deref v2
      let s9 ← lift (Array.to_slice rho)
      let out ← pack.join s8 s9
      let i5 ← groups.public.record_len d
      let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out i5 0#u8
      let s10 := alloc.vec.Vec.deref t1
      let (s11, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let s12 ← groups.public.pack s10 s11 groups.public.NAMES
      let out2 := deref_mut_back s12
      ok (core.result.Result.Ok out2)
    else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::groups::public::kid]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.kid
  (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 105#u8, 100#u8 ]))
  let x ← groups.draw.hk s
  let x1 ← mldsa.keccak.Xof.with x record
  mldsa.keccak.Xof.digest64 x1

/-- [rime_earned::groups::public::certifies]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.certifies
  (kid : Array Std.U8 64#usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice kid)
  let a ← groups.public.number j
  let s1 ← lift (Array.to_slice a)
  pack.join s s1

/-- [rime_earned::groups::public::inner]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.inner
  (d : groups.describe.Description) (record : Slice Std.U8) :
  Result (core.result.Result groups.record.Record Abort)
  := do
  let i := Slice.len record
  let i1 ← groups.public.record_len d
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← params.Row.k2 d.class.row
    let t ← groups.public.unpack record groups.public.NAMES i2
    let rho := Array.repeat 32#usize 0#u8
    let s := alloc.vec.Vec.deref t
    let i3 := alloc.vec.Vec.len t
    let b ← mldsa.verify.reduced s i3
    if b
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) record
          { «end» := 64#usize }
      let b1 ←
        Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s1 d.did
      if b1
      then ok (core.result.Result.Err Abort.Refused)
      else
        let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record
            { start := 256#usize, «end» := groups.public.NAMES }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
        let a ← pack.digest_at record 64#usize
        let a1 ← pack.digest_at record 192#usize
        let rho1 := to_slice_mut_back s4
        let s5 := alloc.vec.Vec.deref t
        groups.record.Record.new d a a1 rho1 s5
    else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::groups::public::tag]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.tag
  (kid : Array Std.U8 64#usize) (i : Std.Usize) (body : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 115#u8, 116#u8, 111#u8, 114#u8, 101#u8 ]))
  let x ← groups.draw.hk s
  let s1 ← lift (Array.to_slice kid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← groups.public.number i
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 body
  groups.public.secret 32#usize x3

/-- [rime_earned::groups::public::string]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.string
  (kid : Array Std.U8 64#usize) (i : Std.Usize) (record : Slice Std.U8)
  (body : Slice Std.U8) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i1 := Slice.len record
  let i2 ← 2#usize + i1
  let i3 := Slice.len body
  let i4 ← i2 + i3
  let i5 ← i4 + 32#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i5
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let a ← groups.public.number i
  let s ← lift (Array.to_slice a)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 record
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 body
  let w ← groups.public.tag kid i body
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s1
  ok v4

/-- [rime_earned::groups::public::signed_by]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.signed_by
  (d : groups.describe.Description) (kid : Array Std.U8 64#usize)
  (j : Std.Usize) (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ← groups.describe.Description.identity d j
  let v ← groups.public.certifies kid j
  let s1 := alloc.vec.Vec.deref v
  capped.ext.verify s groups.public.CONTEXT s1 sig

/-- [rime_earned::groups::public::all_certify]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.all_certify_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some j =>
    if fine
    then
      let i ← capped.ext.SIGNATURE * j
      let i1 ← j + 1#usize
      let i2 ← capped.ext.SIGNATURE * i1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) certificate
          { start := i, «end» := i2 }
      let fine1 ←
        groups.public.signed_by
          { bytes := v, «class» := c, did := a, dealt := b } kid j s
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime_earned::groups::public::all_certify]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.all_certify_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (kid : Array Std.U8 64#usize) (certificate : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => groups.public.all_certify_loop.body v c a b kid
      certificate iter1 fine1)
    (iter, fine)

/-- [rime_earned::groups::public::all_certify]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.all_certify
  (d : groups.describe.Description) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) :
  Result Bool
  := do
  let i ← groups.class.Class.n d.class
  groups.public.all_certify_loop { start := 0#usize, «end» := i } d.bytes
    d.class d.did d.dealt kid certificate true

/-- [rime_earned::groups::public::certified]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.certified
  (d : groups.describe.Description) («name» : Array Std.U8 64#usize)
  (record : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result groups.record.Record Abort)
  := do
  let r ← groups.public.inner d record
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← groups.public.kid record
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a «name»
    if b
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i := Slice.len certificate
      let i1 ← groups.class.Class.n d.class
      let i2 ← capped.ext.SIGNATURE * i1
      if i != i2
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let b1 ← groups.public.all_certify d «name» certificate
        if b1
        then ok (core.result.Result.Ok val)
        else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.record.Record (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::public::group]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.group
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize)
  (record : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← groups.public.for_runs description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← groups.public.certified val kid record certificate
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      groups.record.Record.group val1 kid
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        group.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::public::load]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.load
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize) (i : Std.U16)
  (string : Slice Std.U8) (host_key : Array Std.U8 32#usize)
  (certificate : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← groups.public.for_runs description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← groups.public.record_len val
    let «at» ← 2#usize + i1
    let i2 ← groups.store.size val.class
    let «end» ← «at» + i2
    let i3 := Slice.len string
    let i4 ← «end» + 32#usize
    let i5 ← i4 + groups.store.SEAL
    if i3 != i5
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let r1 ← groups.store.unseal host_key groups.public.OF_RUN string
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) string
            { «end» := «at» }
        ct.open_slice core.marker.CopyU8 s
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) string
            { «end» := 2#usize }
        let a ← lift (core.num.U16.to_le_bytes i)
        let b ← Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s1 a
        if b
        then ok (core.result.Result.Err Abort.Refused)
        else
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) string
              { start := 2#usize, «end» := «at» }
          let r2 ← groups.public.certified val kid s2 certificate
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i6 ← lift (core.convert.num.FromUsizeU16.from i)
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) string
                { start := «at», «end» }
            let w ← groups.public.tag kid i6 s3
            let s4 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
            let i7 ← «end» + 32#usize
            let s5 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) string
                { start := «end», «end» := i7 }
            let b1 ← capped.wipe.same s4 s5
            if b1
            then
              let i8 ← lift (core.convert.num.FromUsizeU16.from i)
              let s6 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) string
                  { start := «at», «end» }
              groups.store.load val1 kid i8 s6
            else ok (core.result.Result.Err Abort.Fault)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              signer.Signer (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::public::add_parcels]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.add_parcels_loop.body
  (n : Std.Usize) (set : Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parcels : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize))
    (Slice Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parcels)
  | some j =>
    let i ← set >>> j
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← 32#usize * i2
    let i4 ← n * «from»
    let i5 ← i4 + j
    let i6 ← Slice.index_usize parcels i5
    let i7 ← i6 + i3
    let s ← Slice.update parcels i5 i7
    ok (cont (iter1, s))

/-- [rime_earned::groups::public::add_parcels]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.add_parcels_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (set : Std.U32)
  (parcels : Slice Std.Usize) («from» : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  loop
    (fun (iter1, parcels1) => groups.public.add_parcels_loop.body n set «from»
      iter1 parcels1)
    (iter, parcels)

/-- [rime_earned::groups::public::add_parcels]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.add_parcels
  (n : Std.Usize) (set : Std.U32) (parcels : Slice Std.Usize) :
  Result (Slice Std.Usize)
  := do
  let «from» ← groups.public.dealer n set
  groups.public.add_parcels_loop { start := 0#usize, «end» := n } n set parcels
    «from»

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::new]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.Relay.new_loop.body
  (n : Std.Usize) (all : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (parcels : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parcels)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all x
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parcels)
    let s1 ← groups.public.add_parcels n i s
    let parcels1 := deref_mut_back s1
    ok (cont (iter1, parcels1))

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::new]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.Relay.new_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (all : alloc.vec.Vec Std.U32) (parcels : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, parcels1) => groups.public.Relay.new_loop.body n all iter1
      parcels1)
    (iter, parcels)

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::new]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.new
  (description : Slice Std.U8) :
  Result (core.result.Result groups.public.Relay Abort)
  := do
  let r ← groups.public.for_runs description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← groups.class.Class.n val.class
    let i ← groups.sets.all n
    let i1 ← groups.class.Class.h val.class
    let all ← groups.sets.subsets i i1
    let i2 ← capped.ext.KEM + 32#usize
    let i3 ← n * n
    let parcels ← alloc.vec.from_elem core.clone.CloneUsize i2 i3
    let i4 := alloc.vec.Vec.len all
    let parcels1 ←
      groups.public.Relay.new_loop { start := 0#usize, «end» := i4 } n all
        parcels
    ok (core.result.Result.Ok
      {
        d := val,
        seen := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
        parcels := parcels1
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.public.Relay (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::common_len]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.common_len
  (self : groups.public.Relay) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.seen
  match i.val with
  | 3 => groups.public.opening_len self.d
  | 4 => ok capped.ext.SIGNATURE
  | _ => ok 64#usize

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::part_len]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.part_len
  (self : groups.public.Relay) (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  if i = j
  then ok 0#usize
  else
    let i1 := alloc.vec.Vec.len self.seen
    match i1.val with
    | 0 =>
      let i2 ← groups.class.Class.n self.d.class
      let i3 ← i2 * i
      let i4 ← i3 + j
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.parcels i4
    | 1 => ok 32#usize
    | 2 => let i2 ← groups.public.sent_len self.d i j
           i2 + 32#usize
    | _ => ok 0#usize

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::message_len]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.Relay.message_len_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ←
      groups.public.Relay.part_len
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          seen := v1,
          parcels := v2
        } i j
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::message_len]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.Relay.message_len_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => groups.public.Relay.message_len_loop.body v c a b v1
      v2 i iter1 sum1)
    (iter, sum)

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::message_len]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.message_len
  (self : groups.public.Relay) (i : Std.Usize) : Result Std.Usize := do
  let sum ← groups.public.Relay.common_len self
  let i1 ← groups.class.Class.n self.d.class
  groups.public.Relay.message_len_loop { start := 0#usize, «end» := i1 }
    self.d.bytes self.d.class self.d.did self.d.dealt self.seen self.parcels i
    sum

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::all_fit]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.Relay.all_fit_loop.body
  (self : groups.public.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some i =>
    let v ← Slice.index_usize messages i
    let i1 := alloc.vec.Vec.len v
    let i2 ← groups.public.Relay.message_len self i
    ok (cont (iter1, fine && (i1 = i2)))

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::all_fit]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.Relay.all_fit_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.public.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => groups.public.Relay.all_fit_loop.body self messages
      iter1 fine1)
    (iter, fine)

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::all_fit]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.all_fit
  (self : groups.public.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len messages
  groups.public.Relay.all_fit_loop { start := 0#usize, «end» := i } self
    messages true

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::hand_on]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.Relay.hand_on_loop.body
  (self : groups.public.Relay) (i : Std.Usize) (message : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (r : groups.public.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × groups.public.Reader) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v, index_mut_back) ← Slice.index_mut_usize out j
    let i1 ← groups.public.Relay.part_len self i j
    let (s, r1) ← groups.public.Reader.take r message i1
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v1
    ok (cont (iter1, s1, r1))

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::hand_on]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.Relay.hand_on_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.public.Relay)
  (i : Std.Usize) (message : Slice Std.U8) (out : Slice (alloc.vec.Vec Std.U8))
  (r : groups.public.Reader) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, r1) => groups.public.Relay.hand_on_loop.body self i
      message iter1 out1 r1)
    (iter, out, r)

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::hand_on]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.hand_on
  (self : groups.public.Relay) (i : Std.Usize) (message : Slice Std.U8)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i1 ← groups.public.Relay.common_len self
  let i2 := Slice.len out
  groups.public.Relay.hand_on_loop { start := 0#usize, «end» := i2 } self i
    message out { «at» := i1 }

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::round]: loop body 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.Relay.round_loop0.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (common : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done common)
  | some i =>
    let v3 ← Slice.index_usize messages i
    let i1 ←
      groups.public.Relay.common_len
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          seen := v1,
          parcels := v2
        }
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v3 { «end» := i1 }
    let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s
    ok (cont (iter1, common1))

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::round]: loop 0:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.Relay.round_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (common : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, common1) => groups.public.Relay.round_loop0.body v c a b v1 v2
      messages iter1 common1)
    (iter, common)

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::round]: loop body 1:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.public.Relay.round_loop1.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v3 ← Slice.index_usize messages i
    let s := alloc.vec.Vec.deref v3
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ←
      groups.public.Relay.hand_on
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          seen := v1,
          parcels := v2
        } i s s1
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::round]: loop 1:
    Source: 'rime-earned/src/groups/public.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.public.Relay.round_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => groups.public.Relay.round_loop1.body v c a b v1 v2
      messages iter1 out1)
    (iter, out)

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::round]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.round
  (self : groups.public.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    groups.public.Relay)
  := do
  let n ← groups.class.Class.n self.d.class
  let i := Slice.len messages
  if i != n
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i1 := alloc.vec.Vec.len self.seen
    if i1 >= 5#usize
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let b ← groups.public.Relay.all_fit self messages
      if b
      then
        let i2 ← groups.public.Relay.common_len self
        let i3 ← n * i2
        let common := alloc.vec.Vec.with_capacity Std.U8 i3
        let common1 ←
          groups.public.Relay.round_loop0 { start := 0#usize, «end» := n }
            self.d.bytes self.d.class self.d.did self.d.dealt self.seen
            self.parcels messages common
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 common1
        let out ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            v n
        let out1 ←
          groups.public.Relay.round_loop1 { start := 0#usize, «end» := n }
            self.d.bytes self.d.class self.d.did self.d.dealt self.seen
            self.parcels messages out
        let v1 ← alloc.vec.Vec.push self.seen common1
        ok (core.result.Result.Ok out1, { self with seen := v1 })
      else ok (core.result.Result.Err Abort.Malformed, self)

/-- [rime_earned::groups::public::{rime_earned::groups::public::Relay}::record]:
    Source: 'rime-earned/src/groups/public.rs' -/
def _root_.rime_earned.groups.public.Relay.record
  (self : groups.public.Relay) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize))
    Abort)
  := do
  let i := alloc.vec.Vec.len self.seen
  if i < 4#usize
  then ok (core.result.Result.Err Abort.Refused)
  else
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 0#usize
    let s := alloc.vec.Vec.deref v
    let sid ← groups.public.view self.d s
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let (rho, salt) ← groups.public.toss self.d sid s1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 2#usize
    let s2 := alloc.vec.Vec.deref v2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 3#usize
    let s3 := alloc.vec.Vec.deref v3
    let r ← groups.public.record self.d sid rho salt s2 s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s4 := alloc.vec.Vec.deref val
      let «name» ← groups.public.kid s4
      ok (core.result.Result.Ok (val, «name»))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize))
        (core.convert.FromSame Abort) residual

end rime_earned
