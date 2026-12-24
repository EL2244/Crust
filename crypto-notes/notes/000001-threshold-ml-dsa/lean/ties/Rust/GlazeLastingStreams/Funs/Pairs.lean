-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingStreams.Types
import Rust.GlazeLastingStreams.Funs.Lanes
import Rust.GlazeLastingStreams.Funs.Member
import Rust.GlazeLastingStreams.Funs.ZeroizeSrcLib
import Rust.GlazeLastingStreams.Funs.ZqMany
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::pairs::draw_p]: loop body 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pairs.draw_p_loop.body
  (s : mldsa.keccak.Stream) (b : zeroize.Zeroizing (Array Std.U8 8#usize)) :
  Result (ControlFlow (mldsa.keccak.Stream × (zeroize.Zeroizing (Array Std.U8
    8#usize))) (mldsa.keccak.Stream × Std.U64))
  := do
  let (a, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := 6#usize }
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let a1 := index_mut_back s3
  let b1 := deref_mut_back a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      8#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let i ← lift (core.num.U64.from_le_bytes a2)
  let i1 ← 1#u64 <<< 44#i32
  let i2 ← i1 - 1#u64
  let x ← lift (i &&& i2)
  let i3 ← moulin_core.field.P
  let b2 ← ct.open core.core.marker.CopyBool (x < i3)
  if b2
  then ok (done (s2, x))
  else ok (cont (s2, b1))

/-- [glaze_lasting::pairs::draw_p]: loop 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pairs.draw_p_loop
  (s : mldsa.keccak.Stream) (b : zeroize.Zeroizing (Array Std.U8 8#usize)) :
  Result (mldsa.keccak.Stream × Std.U64)
  := do
  loop
    (fun (s1, b1) => pairs.draw_p_loop.body s1 b1)
    (s, b)

/-- [glaze_lasting::pairs::draw_p]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.draw_p
  (s : mldsa.keccak.Stream) :
  Result (moulin_core.field.Fp × mldsa.keccak.Stream)
  := do
  let a := Array.repeat 8#usize 0#u8
  let b ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 8#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (s1, x) ← pairs.draw_p_loop s b
  let f ← moulin_core.field.Fp.reduce x
  ok (f, s1)

/-- [glaze_lasting::pairs::TAG]
    Source: 'glaze/lasting/src/pairs.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.pairs.TAG : Std.Usize := 32#usize

/-- [glaze_lasting::pairs::absorb_parts]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.absorb_parts
  (x : mldsa.keccak.Xof) (parts : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    let i1 ← «from» + 1#usize
    pairs.absorb_parts x1 parts i1
  else ok x
partial_fixpoint

/-- [glaze_lasting::pairs::ordered]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.ordered
  {T : Type} (first : Bool) (a : T) (b : T) : Result (Array T 2#usize) := do
  if first
  then ok (Array.make 2#usize [ a, b ])
  else ok (Array.make 2#usize [ b, a ])

/-- [glaze_lasting::pairs::moved_q]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.moved_q (add : Bool) (a : zq.Zq) (b : zq.Zq) : Result zq.Zq := do
  if add
  then zq.Zq.Insts.CoreOpsArithAddZqZq.add a b
  else zq.Zq.Insts.CoreOpsArithSubZqZq.sub a b

/-- [glaze_lasting::pairs::moved_p]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.moved_p
  (add : Bool) (a : moulin_core.field.Fp) (b : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  if add
  then moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add a b
  else moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub a b

/-- [glaze_lasting::pairs::add_draws]: loop body 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pairs.add_draws_loop.body
  (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (values : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let (x, s1) ← pairs.draw_p s
    let f ← Slice.index_usize values i
    let f1 ← pairs.moved_p add f x
    let s2 ← Slice.update values i f1
    ok (cont (iter1, s1, s2))

/-- [glaze_lasting::pairs::add_draws]: loop 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pairs.add_draws_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (add : Bool) (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, s1, values1) => pairs.add_draws_loop.body add iter1 s1
      values1)
    (iter, s, values)

/-- [glaze_lasting::pairs::add_draws]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.add_draws
  (s : mldsa.keccak.Stream) (add : Bool) (values : Slice moulin_core.field.Fp)
  :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len values
  pairs.add_draws_loop { start := 0#usize, «end» := i } s add values

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Lanes}::add]: loop body 1:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pairs.Lanes.add_loop0_loop0.body
  (v : alloc.vec.Vec Bool) (x : Slice zq.Zq) (count : Std.Usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq)) (Slice
    zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v l
    let z ← Slice.index_usize values i
    let i1 ← l * count
    let i2 ← i1 + i
    let z1 ← Slice.index_usize x i2
    let z2 ← pairs.moved_q b z z1
    let s ← Slice.update values i z2
    ok (cont (iter1, s))

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Lanes}::add]: loop 1:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pairs.Lanes.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (x : Slice zq.Zq) (values : Slice zq.Zq) (count : Std.Usize) (l : Std.Usize)
  :
  Result (Slice zq.Zq)
  := do
  loop
    (fun (iter1, values1) => pairs.Lanes.add_loop0_loop0.body v x count l iter1
      values1)
    (iter, values)

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Lanes}::add]: loop body 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pairs.Lanes.add_loop0.body
  (v : alloc.vec.Vec Bool) (x : Slice zq.Zq) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : Slice zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq)) (Slice
    zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let values1 ←
      pairs.Lanes.add_loop0_loop0 { start := 0#usize, «end» := count } v x
        values count l
    ok (cont (iter1, values1))

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Lanes}::add]: loop 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pairs.Lanes.add_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (x : Slice zq.Zq) (values : Slice zq.Zq) (count : Std.Usize) :
  Result (Slice zq.Zq)
  := do
  loop
    (fun (iter1, values1) => pairs.Lanes.add_loop0.body v x count iter1
      values1)
    (iter, values)

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Lanes}::add]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Lanes.add
  (self : pairs.Lanes) (x : Slice zq.Zq) (values : Slice zq.Zq) :
  Result ((Slice zq.Zq) × (Slice zq.Zq))
  := do
  let count := Slice.len values
  let s := alloc.vec.Vec.deref self.starts
  let x1 ← zq.many.fill s count x
  let i := alloc.vec.Vec.len self.adds
  let values1 ←
    pairs.Lanes.add_loop0 { start := 0#usize, «end» := i } self.adds x1 values
      count
  ok (x1, values1)

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::new]: loop body 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pairs.Pairs.new_loop.body
  (member1 : member.Member) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))) × Std.Usize) ((zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, place))
  | some l =>
    let i ← Slice.index_usize set l
    let i1 ← member.Member.impl.party member1
    if i = i1
    then ok (cont (iter1, keys, l))
    else
      let i2 ← Slice.index_usize set l
      let a ← member.Member.pair member1 i2
      let s ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
      let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/pair") s1
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          keys
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v l
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
      let (_, s3) ← glaze.draw.Draw.fill d s2
      let a2 := to_slice_mut_back s3
      let v1 := index_mut_back a2
      let keys1 := deref_mut_back v1
      ok (cont (iter1, keys1, place))

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::new]: loop 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pairs.Pairs.new_loop
  (iter : core.ops.range.Range Std.Usize) (member1 : member.Member)
  (set : Slice Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (place : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, keys1, place1) => pairs.Pairs.new_loop.body member1 set iter1
      keys1 place1)
    (iter, keys, place)

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::new]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.new
  (member1 : member.Member) (set : Slice Std.Usize) : Result pairs.Pairs := do
  let a := Array.repeat 32#usize 0#u8
  let i := Slice.len set
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a i
  let keys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len set
  let (keys1, place) ←
    pairs.Pairs.new_loop { start := 0#usize, «end» := i1 } member1 set keys
      0#usize
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
  ok { set := v1, place, keys := keys1 }

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::channel_keys]: loop body 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pairs.Pairs.channel_keys_loop.body
  (member1 : member.Member) (set : Slice Std.Usize)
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
  | some l =>
    let i ← Slice.index_usize set l
    let i1 ← member.Member.impl.party member1
    if i != i1
    then
      let i2 ← Slice.index_usize set l
      let a ← member.Member.pair member1 i2
      let s ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
      let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/engine-pair") s1
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys
      let i3 ← 32#usize * l
      let i4 ← l + 1#usize
      let i5 ← 32#usize * i4
      let (s2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start := i3, «end» := i5 }
      let (_, s3) ← glaze.draw.Draw.fill d s2
      let v1 := index_mut_back s3
      let keys1 := deref_mut_back v1
      ok (cont (iter1, keys1))
    else ok (cont (iter1, keys))

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::channel_keys]: loop 0:
    Source: 'glaze/lasting/src/pairs.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pairs.Pairs.channel_keys_loop
  (iter : core.ops.range.Range Std.Usize) (member1 : member.Member)
  (set : Slice Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => pairs.Pairs.channel_keys_loop.body member1 set iter1
      keys1)
    (iter, keys)

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::channel_keys]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.channel_keys
  (member1 : member.Member) (set : Slice Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len set
  let i1 ← 32#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := Slice.len set
  pairs.Pairs.channel_keys_loop { start := 0#usize, «end» := i2 } member1 set
    keys

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::len]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.len (self : pairs.Pairs) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.set)

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::party]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.party (self : pairs.Pairs) : Result Std.Usize := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.set self.place

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::stream]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.stream
  (self : pairs.Pairs) (other : Std.Usize) (label : Str)
  (numbers : Array Std.Usize 2#usize) (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Stream
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.keys
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) v other
  let s ← lift (Array.to_slice a)
  let s1 ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let i ← Array.index_usize numbers 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Array.index_usize numbers 1#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
  let x1 ← mldsa.keccak.Xof.absorb_string x s2
  let x2 ← pairs.absorb_parts x1 parts 0#usize
  mldsa.keccak.Xof.finish_kmac_xof x2

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::both]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.both
  (self : pairs.Pairs) (other : Std.Usize) (label : Str)
  (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Stream
  := do
  let a ← pairs.Pairs.party self
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.set other
  let a1 ← pairs.ordered (a < b) a b
  pairs.Pairs.stream self other label a1 parts

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::starts]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.starts
  (self : pairs.Pairs) (k : Std.Usize) («end» : Std.Usize) (label : Str)
  (parts : Slice (Slice Std.U8)) (lanes1 : pairs.Lanes) :
  Result pairs.Lanes
  := do
  let i ← lift (UScalar.cast_fromBool .Usize (k >= self.place))
  let other ← k + i
  if k < «end»
  then
    let i1 ← pairs.Pairs.len self
    if other < i1
    then
      let i2 ← pairs.Pairs.party self
      let own ← lift (UScalar.cast .U8 i2)
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.set other
      let far ← lift (UScalar.cast .U8 i3)
      let numbers ← pairs.ordered (self.place < other) own far
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.keys
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v other
      let s ← lift (Array.to_slice numbers)
      let s1 ← zq.many.Start.new (some a) label s parts
      let v1 ← alloc.vec.Vec.push lanes1.starts s1
      let v2 ← alloc.vec.Vec.push lanes1.adds (self.place < other)
      let i4 ← k + 1#usize
      pairs.Pairs.starts self i4 «end» label parts { starts := v1, adds := v2 }
    else ok lanes1
  else ok lanes1
partial_fixpoint

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::add_runs]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.add_runs
  (self : pairs.Pairs) (run : Std.Usize) (label : Str)
  (parts : Slice (Slice Std.U8)) (x : Slice zq.Zq) (values : Slice zq.Zq) :
  Result ((Slice zq.Zq) × (Slice zq.Zq))
  := do
  let i ← pairs.Pairs.len self
  let i1 ← i - 1#usize
  let i2 ← core.num.Usize.div_ceil i1 lanes.LANES
  if run < i2
  then
    let v := alloc.vec.Vec.with_capacity zq.many.Start lanes.LANES
    let v1 := alloc.vec.Vec.with_capacity Bool lanes.LANES
    let i3 ← lanes.LANES * run
    let i4 ← run + 1#usize
    let i5 ← lanes.LANES * i4
    let lanes1 ←
      pairs.Pairs.starts self i3 i5 label parts { starts := v, adds := v1 }
    let (x1, values1) ← pairs.Lanes.add lanes1 x values
    let i6 ← run + 1#usize
    pairs.Pairs.add_runs self i6 label parts x1 values1
  else ok (x, values)
partial_fixpoint

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::add_zero_q]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.add_zero_q
  (self : pairs.Pairs) (label : Str) (parts : Slice (Slice Std.U8))
  (values : Slice zq.Zq) :
  Result (Slice zq.Zq)
  := do
  let i := Slice.len values
  let i1 ← lanes.LANES * i
  let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i1
  let x ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, _) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) x
  let (s, _) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, values1) ← pairs.Pairs.add_runs self 0#usize label parts s values
  ok values1

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::add_one]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.add_one
  (self : pairs.Pairs) (other : Std.Usize) (label : Str)
  (parts : Slice (Slice Std.U8)) (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  if other != self.place
  then
    let s ← pairs.Pairs.both self other label parts
    pairs.add_draws s (self.place < other) values
  else ok values

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::add_from]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.add_from
  (self : pairs.Pairs) (other : Std.Usize) (label : Str)
  (parts : Slice (Slice Std.U8)) (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← pairs.Pairs.len self
  if other < i
  then
    let values1 ← pairs.Pairs.add_one self other label parts values
    let i1 ← other + 1#usize
    pairs.Pairs.add_from self i1 label parts values1
  else ok values
partial_fixpoint

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::add_zero_p]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.add_zero_p
  (self : pairs.Pairs) (label : Str) (parts : Slice (Slice Std.U8))
  (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  pairs.Pairs.add_from self 0#usize label parts values

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::tag]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.tag
  (self : pairs.Pairs) (other : Std.Usize) (to_other : Bool) (step : Std.U8)
  (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let own ← pairs.Pairs.party self
  let far ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.set other
  let out := Array.repeat 32#usize 0#u8
  let numbers ←
    if to_other
    then ok (Array.make 2#usize [ own, far ] : Array Std.Usize 2#usize)
    else ok (Array.make 2#usize [ far, own ] : Array Std.Usize 2#usize)
  let s ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, context, message ]))
  let s2 ← pairs.Pairs.stream self other (Rust.toStr "glaze-lasting/tag") numbers s1
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (to_slice_mut_back s4)

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::hand]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.hand
  (self : pairs.Pairs) (other : Std.Usize) (step : Std.U8)
  (context : Slice Std.U8) (message : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out message
  let a ← pairs.Pairs.tag self other true step context message
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [glaze_lasting::pairs::{glaze_lasting::pairs::Pairs}::handed]:
    Source: 'glaze/lasting/src/pairs.rs' -/
def _root_.glaze_lasting.pairs.Pairs.handed
  (self : pairs.Pairs) (other : Std.Usize) (step : Std.U8)
  (context : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (Option (Slice Std.U8))
  := do
  let i := Slice.len bytes
  let o ← lift (Usize.checked_sub i pairs.TAG)
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := val }
    let due ← pairs.Pairs.tag self other false step context s
    let s1 ← lift (Array.to_slice due)
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := val }
    let b ← moulin_mpc.channel.same s1 s2
    if b
    then
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := val }
      ok (some s3)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Slice Std.U8) residual

end glaze_lasting
