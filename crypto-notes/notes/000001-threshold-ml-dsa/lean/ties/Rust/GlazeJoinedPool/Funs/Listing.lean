-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedPool.Types
import Rust.GlazeJoinedPool.Funs.Tossed
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::listing::{impl core::ops::drop::Drop for glaze_joined::listing::Shares}::drop]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Shares.Insts.CoreOpsDropDrop.drop
  (self : listing.Shares) : Result listing.Shares := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.e
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.mu
  ok { e := v, mu := v1 }

/-- [glaze_joined::listing::FOUR]
    Source: 'glaze/joined/src/listing.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.listing.FOUR : Std.Usize := 22#usize

/-- [glaze_joined::listing::KEY_BLOCK]
    Source: 'glaze/joined/src/listing.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.listing.KEY_BLOCK : Std.U32 := core.num.U32.MAX

/-- [glaze_joined::listing::{impl core::clone::Clone for glaze_joined::listing::Setting}::clone]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Setting.Insts.CoreCloneClone.clone
  (self : listing.Setting) : Result listing.Setting := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.set
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.group
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  let i ← lift (core.clone.impls.CloneUsize.clone self.blocks)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.per_block)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.threshold)
  let l ← form.Layout.Insts.CoreCloneClone.clone self.layout
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.secret)
  let b ← lift (core.clone.impls.CloneBool.clone self.tossed)
  ok
    {
      set := v,
      group := a,
      «name» := a1,
      blocks := i,
      per_block := i1,
      threshold := i2,
      layout := l,
      secret := i3,
      tossed := b
    }

/-- [glaze_joined::listing::{glaze_joined::listing::Setting}::quartets]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Setting.quartets (self : listing.Setting) : Result Std.Usize := do
  let i ← self.blocks * self.per_block
  core.num.Usize.div_ceil i 4#usize

/-- [glaze_joined::listing::{glaze_joined::listing::Setting}::entry]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Setting.entry (self : listing.Setting) : Result Std.Usize := do
  let i ← self.layout.block.digest * self.blocks
  let i1 ← i + self.layout.key.digest
  i1 + 64#usize

/-- [glaze_joined::listing::{glaze_joined::listing::Setting}::rooted]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Setting.rooted (self : listing.Setting) : Result Std.Usize := do
  let i ← tossed.SHORT * self.blocks
  i + 64#usize

/-- [glaze_joined::listing::{glaze_joined::listing::Setting}::tied]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Setting.tied (self : listing.Setting) : Result Std.Usize := do
  let i ← form.Layout.key_proof self.layout
  listing.FOUR + i

/-- [glaze_joined::listing::long]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.long
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let d ← glaze.draw.Draw.new label parts
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← glaze.draw.Draw.fill d s
  ok (to_slice_mut_back s1)

/-- [glaze_joined::listing::link]: loop body 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.link_loop0_loop0.body
  (e : Slice glaze_proof.field.Fp)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (f, index_mut_back) ← Array.index_mut_usize out j
    let a ← Array.index_usize lambda p
    let f1 ← Array.index_usize a j
    let f2 ← Slice.index_usize e p
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f3
    let a1 := index_mut_back f4
    ok (cont (iter1, a1))

/-- [glaze_joined::listing::link]: loop 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.link_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (e : Slice glaze_proof.field.Fp)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (out : Array glaze_proof.field.Fp 4#usize) (p : Std.Usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, out1) => listing.link_loop0_loop0.body e lambda p iter1 out1)
    (iter, out)

/-- [glaze_joined::listing::link]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.link_loop0.body
  (e : Slice glaze_proof.field.Fp)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let out1 ←
      listing.link_loop0_loop0 { start := 0#usize, «end» := 4#usize } e lambda
        out p
    ok (cont (iter1, out1))

/-- [glaze_joined::listing::link]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.link_loop0
  (iter : core.ops.range.Range Std.Usize) (e : Slice glaze_proof.field.Fp)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (out : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, out1) => listing.link_loop0.body e lambda iter1 out1)
    (iter, out)

/-- [glaze_joined::listing::link]:
    Source: 'glaze/joined/src/listing.rs' -/
@[reducible]
def _root_.glaze_joined.listing.link
  (e : Slice glaze_proof.field.Fp) (mu : Array glaze_proof.field.Fp 4#usize)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  listing.link_loop0 { start := 0#usize, «end» := 4#usize } e lambda mu

/-- [glaze_joined::listing::write_four]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.write_four
  (x : Array glaze_proof.field.Fp 4#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice x)
  wire.put_fps s

/-- [glaze_joined::listing::read_four]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.read_four
  (b : Slice Std.U8) :
  Result (Option (Array glaze_proof.field.Fp 4#usize))
  := do
  let r ← glaze_proof.pack.Reader.new b
  let (f, r1) ← glaze_proof.pack.Reader.fp r
  let (f1, r2) ← glaze_proof.pack.Reader.fp r1
  let (f2, r3) ← glaze_proof.pack.Reader.fp r2
  let (f3, r4) ← glaze_proof.pack.Reader.fp r3
  let (b1, _) ← glaze_proof.pack.Reader.end r4
  if b1
  then ok (some (Array.make 4#usize [ f, f1, f2, f3 ]))
  else ok none

/-- [glaze_joined::listing::commitment]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.commitment
  (sid : Array Std.U8 64#usize) (party : Std.Usize) (secret : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, secret ]))
  listing.long (Rust.toStr "glaze-joined/toss-commit") s2

/-- [glaze_joined::listing::toss_seed]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.toss_seed_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (sid : Array Std.U8 64#usize)
  (list : Slice Std.U8) (secrets : Slice Std.U8) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (opens : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opens)
  | some p =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v p
    let i2 ← i * p
    let i3 ← p + 1#usize
    let i4 ← i * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) secrets { start := i2, «end» := i4 }
    let due ← listing.commitment sid i1 s
    let s1 ← lift (Array.to_slice due)
    let i5 ← p + 1#usize
    let i6 ← size * i5
    let i7 ← i6 - 64#usize
    let i8 ← p + 1#usize
    let i9 ← size * i8
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) list { start := i7, «end» := i9 }
    let b ← moulin_mpc.channel.same s1 s2
    ok (cont (iter1, opens && b))

/-- [glaze_joined::listing::toss_seed]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.toss_seed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (sid : Array Std.U8 64#usize) (list : Slice Std.U8)
  (secrets : Slice Std.U8) (size : Std.Usize) (opens : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, opens1) => listing.toss_seed_loop.body v i sid list secrets
      size iter1 opens1)
    (iter, opens)

/-- [glaze_joined::listing::toss_seed]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.toss_seed
  (s : listing.Setting) (sid : Array Std.U8 64#usize)
  (digest : Array Std.U8 64#usize) (list : Slice Std.U8)
  (secrets : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 64#usize) moulin_mpc.error.Abort)
  := do
  let members := alloc.vec.Vec.len s.set
  let size ← listing.Setting.entry s
  let i := Slice.len list
  let i1 ← members * size
  let b : Bool ←
    if i = i1
    then
      do
      let i2 := Slice.len secrets
      let i3 ← members * s.secret
      ok (i2 = i3)
    else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Form b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let opens ←
      listing.toss_seed_loop { start := 0#usize, «end» := members } s.set
        s.secret sid list secrets size true
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Opening opens
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 ← lift (Array.to_slice s.group)
      let s2 ← lift (Array.to_slice s.name)
      let s3 ← lift (Array.to_slice digest)
      let s4 ←
        lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, secrets ]))
      let a ← listing.long (Rust.toStr "glaze-joined/toss") s4
      ok (core.result.Result.Ok a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 64#usize) (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- [glaze_joined::listing::key_binding]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.key_binding
  (toss1 : Array Std.U8 64#usize) (party : Std.Usize)
  (tie : Array glaze_proof.field.Fp 4#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice toss1)
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let v ← listing.write_four tie
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  listing.long (Rust.toStr "glaze-joined/key-statement") s3

/-- [glaze_joined::listing::pad]: loop body 2:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.pad_loop0_loop0_loop0.body
  (sign1 : glaze_proof.field.Fp) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × glaze.draw.Draw) ((alloc.vec.Vec
    glaze_proof.field.Fp) × glaze.draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, d))
  | some p =>
    let i ← 4#usize * g
    let i1 ← i + p
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i1
    let i2 ← glaze.params.P
    let (i3, d1) ← glaze.draw.Draw.below d i2
    let f1 ← glaze_proof.field.Fp.new i3
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul sign1 f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let v1 := index_mut_back f3
    ok (cont (iter1, v1, d1))

/-- [glaze_joined::listing::pad]: loop 2:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.pad_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (d : glaze.draw.Draw)
  (sign1 : glaze_proof.field.Fp) (g : Std.Usize) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × glaze.draw.Draw)
  := do
  loop
    (fun (iter1, v1, d1) => listing.pad_loop0_loop0_loop0.body sign1 g iter1 v1
      d1)
    (iter, v, d)

/-- [glaze_joined::listing::pad]: loop body 3:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.pad_loop0_loop0_loop1.body
  (sign1 : glaze_proof.field.Fp) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)) × glaze.draw.Draw) ((alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)) × glaze.draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, d))
  | some j =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) v g
    let (f, index_mut_back1) ← Array.index_mut_usize a j
    let i ← glaze.params.P
    let (i1, d1) ← glaze.draw.Draw.below d i
    let f1 ← glaze_proof.field.Fp.new i1
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul sign1 f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let a1 := index_mut_back1 f3
    let v1 := index_mut_back a1
    ok (cont (iter1, v1, d1))

/-- [glaze_joined::listing::pad]: loop 3:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.pad_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (d : glaze.draw.Draw) (sign1 : glaze_proof.field.Fp) (g : Std.Usize) :
  Result ((alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) ×
    glaze.draw.Draw)
  := do
  loop
    (fun (iter1, v1, d1) => listing.pad_loop0_loop0_loop1.body sign1 g iter1 v1
      d1)
    (iter, v, d)

/-- [glaze_joined::listing::pad]: loop body 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.pad_loop0_loop0.body
  (sign1 : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (v1 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)) × glaze.draw.Draw) ((alloc.vec.Vec glaze_proof.field.Fp) ×
    (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some g =>
    let (v2, d1) ←
      listing.pad_loop0_loop0_loop0 { start := 0#usize, «end» := 4#usize } v d
        sign1 g
    let (v3, d2) ←
      listing.pad_loop0_loop0_loop1 { start := 0#usize, «end» := 4#usize } v1
        d1 sign1 g
    ok (cont (iter1, v2, v3, d2))

/-- [glaze_joined::listing::pad]: loop 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.pad_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (v1 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (d : glaze.draw.Draw) (sign1 : glaze_proof.field.Fp) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)))
  := do
  loop
    (fun (iter1, v2, v3, d1) => listing.pad_loop0_loop0.body sign1 iter1 v2 v3
      d1)
    (iter, v, v1, d)

/-- [glaze_joined::listing::pad]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.pad_loop0.body
  (pairs : Slice Std.U8) (own : Std.Usize) (set : Slice Std.Usize)
  (sid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (shares : listing.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × listing.Shares)
    listing.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some place1 =>
    if place1 = own
    then ok (cont (iter1, shares))
    else
      let me ← Slice.index_usize set own
      let other ← Slice.index_usize set place1
      let (low, high) ← if me < other
                        then ok (me, other)
                        else ok (other, me)
      let i ← lift (UScalar.cast .U16 low)
      let low1 ← lift (core.num.U16.to_le_bytes i)
      let i1 ← lift (UScalar.cast .U16 high)
      let high1 ← lift (core.num.U16.to_le_bytes i1)
      let i2 ← 32#usize * place1
      let i3 ← place1 + 1#usize
      let i4 ← 32#usize * i3
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) pairs
          { start := i2, «end» := i4 }
      let s1 ← lift (Array.to_slice sid)
      let s2 ← lift (Array.to_slice low1)
      let s3 ← lift (Array.to_slice high1)
      let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
      let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/pads") s4
      let sign1 ←
        if me < other
        then ok glaze_proof.field.Fp.ONE
        else
          glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg
            glaze_proof.field.Fp.ONE
      let i5 := alloc.vec.Vec.len shares.mu
      let (v, v1) ←
        listing.pad_loop0_loop0 { start := 0#usize, «end» := i5 } shares.e
          shares.mu d sign1
      ok (cont (iter1, { e := v, mu := v1 }))

/-- [glaze_joined::listing::pad]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.pad_loop0
  (iter : core.ops.range.Range Std.Usize) (shares : listing.Shares)
  (pairs : Slice Std.U8) (own : Std.Usize) (set : Slice Std.Usize)
  (sid : Array Std.U8 64#usize) :
  Result listing.Shares
  := do
  loop
    (fun (iter1, shares1) => listing.pad_loop0.body pairs own set sid iter1
      shares1)
    (iter, shares)

/-- [glaze_joined::listing::pad]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.pad
  (shares : listing.Shares) (pairs : Slice Std.U8) (own : Std.Usize)
  (set : Slice Std.Usize) (sid : Array Std.U8 64#usize) :
  Result listing.Shares
  := do
  let i := Slice.len set
  listing.pad_loop0 { start := 0#usize, «end» := i } shares pairs own set sid

/-- [glaze_joined::listing::{impl core::cmp::PartialEq<glaze_joined::listing::Turn> for glaze_joined::listing::Turn}::eq]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Turn.Insts.CoreCmpPartialEqTurn.eq
  (self : listing.Turn) (other : listing.Turn) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [glaze_joined::listing::first_turn]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.first_turn (tossed1 : Bool) : Result listing.Turn := do
  if tossed1
  then ok listing.Turn.Roots
  else ok listing.Turn.List

/-- [glaze_joined::listing::{impl core::ops::drop::Drop for glaze_joined::listing::Lister}::drop]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.Insts.CoreOpsDropDrop.drop
  (self : listing.Lister) : Result listing.Lister := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.kappa
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.coins
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.secret
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.key_seed
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.early
  ok
    {
      self
        with
        kappa := a, coins := a1, secret := v, key_seed := a2, early := a3
    }

/-- [glaze_joined::pool::{glaze_joined::pool::Ready}::empty]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Ready.empty
  (s : listing.Setting) (place1 : Std.Usize) : Result pool.Ready := do
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 64#usize 0#u8
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize s.set
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) 
      s.set place1
  let i1 ← listing.Setting.quartets s
  let v1 := alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 4#usize) i1
  let i2 ← listing.Setting.quartets s
  let v2 := alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 4#usize) i2
  let i3 := alloc.vec.Vec.len s.set
  let v3 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i3
  let a3 := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
  let i4 := alloc.vec.Vec.len s.set
  let v4 ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize
      glaze_proof.field.Fp.Insts.CoreCloneClone) a3 i4
  let a4 := Array.repeat 32#usize 0#u8
  let v5 ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a4
      s.blocks
  let v6 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) s.blocks
  let v7 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) s.blocks
  let a5 := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
  let a6 := Array.repeat 64#usize 0#u8
  let i5 := alloc.vec.Vec.len s.set
  let v8 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i5
  ok
    {
      sid := a,
      last := a1,
      toss := a2,
      set := v,
      party := i,
      group := s.group,
      «name» := s.name,
      blocks := s.blocks,
      per_block := s.per_block,
      e := (alloc.vec.Vec.new glaze_proof.field.Fp),
      mu := (alloc.vec.Vec.new (Array glaze_proof.field.Fp 4#usize)),
      own_links := v1,
      links := v2,
      nodes := v3,
      ties := v4,
      seeds := v5,
      caps := v6,
      leaves := v7,
      nu := a5,
      early := a6,
      roots := v8,
      halves := (alloc.vec.Vec.new Std.U8)
    }

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::new]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.new
  (setting : listing.Setting) (place1 : Std.Usize)
  (kappa : Array Std.I32 128#usize) (coins : Array Std.U8 64#usize) :
  Result listing.Lister
  := do
  let a := Array.repeat 128#usize 0#i32
  let a1 := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let s1 ← lift (Array.to_slice kappa)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI32 s s1
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
  let s4 ← lift (Array.to_slice coins)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let s6 ← listing.Setting.Insts.CoreCloneClone.clone setting
  let t ← listing.first_turn setting.tossed
  let k := to_slice_mut_back s2
  let c := to_slice_mut_back1 s5
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 setting.secret
  let a2 := Array.repeat 32#usize 0#u8
  let a3 := Array.repeat 32#usize 0#u8
  let a4 := Array.repeat 64#usize 0#u8
  let r ← pool.Ready.empty setting place1
  ok
    {
      setting := s6,
      place := place1,
      turn := t,
      kappa := k,
      coins := c,
      secret := v,
      key_seed := a2,
      early := a3,
      roots := (alloc.vec.Vec.new Std.U8),
      entry := (alloc.vec.Vec.new Std.U8),
      list := (alloc.vec.Vec.new Std.U8),
      digest := a4,
      pool := r
    }

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::take]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.take
  (self : listing.Lister) (turn : listing.Turn) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × listing.Lister)
  := do
  let due ← listing.Turn.Insts.CoreCmpPartialEqTurn.eq self.turn turn
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn due
  ok (r, { self with turn := listing.Turn.Over })

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::block]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.block_loop.body
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (v1 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (context : Array Std.U8 70#usize) (a : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (pre : alloc.vec.Vec relation.Pre) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    relation.Pre)) (alloc.vec.Vec relation.Pre))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pre)
  | some attempt =>
    let s ← lift (Array.to_slice context)
    let f ← blocks.fixed s a attempt
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref v1
    let p ← blocks.pre f s1 s2 attempt
    let pre1 ← alloc.vec.Vec.push pre p
    ok (cont (iter1, pre1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::block]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.block_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (v1 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (context : Array Std.U8 70#usize) (a : Array Std.U8 32#usize)
  (pre : alloc.vec.Vec relation.Pre) :
  Result (alloc.vec.Vec relation.Pre)
  := do
  loop
    (fun (iter1, pre1) => listing.Lister.block_loop.body v v1 context a iter1
      pre1)
    (iter, pre)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::block]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.block
  (self : listing.Lister) (b : Std.Usize) :
  Result ((Array Std.U8 64#usize) × listing.Lister)
  := do
  let i ← lift (UScalar.cast .U32 b)
  let context ← toss.context self.pool.sid self.pool.party i
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.pool.seeds b
  let pre := alloc.vec.Vec.with_capacity relation.Pre self.setting.per_block
  let i1 ← b * self.setting.per_block
  let i2 ← b + 1#usize
  let i3 ← i2 * self.setting.per_block
  let pre1 ←
    listing.Lister.block_loop { start := i1, «end» := i3 } self.pool.e
      self.pool.mu context a pre
  let i4 ← b * self.setting.per_block
  let i5 ← lift (UScalar.cast .U64 i4)
  let s := alloc.vec.Vec.deref pre1
  let leaves ←
    relation.leaves
      {
        layout := self.setting.layout,
        context,
        seed := a,
        kappa := self.kappa,
        nu := self.pool.nu
      } i5 s
  let s1 ← lift (Array.to_slice context)
  let s2 := alloc.vec.Vec.deref leaves
  let («over», _) ←
    blocks.root_and_path self.setting.layout.block.digest s1 s2 0#usize
  let s3 := alloc.vec.Vec.deref leaves
  let v ← blocks.packed self.setting.layout.block.digest s3
  let v1 ← alloc.vec.Vec.push self.pool.leaves v
  if self.setting.tossed
  then
    let i6 ← listing.Setting.rooted self.setting
    let i7 ← i6 * self.place
    let i8 ← tossed.SHORT * b
    let «at» ← i7 + i8
    let i9 ← «at» + tossed.SHORT
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.roots { start := «at», «end» := i9 }
    let root ← blocks.shorts tossed.SHORT s4
    let s5 ← lift (Array.to_slice context)
    let gamma ← tossed.coefficients self.pool.early s5
    let s6 ← lift (Array.to_slice context)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) root 0#usize
    let s7 := alloc.vec.Vec.deref gamma
    let a2 ←
      relation.tossed.digest
        {
          layout := self.setting.layout,
          context,
          seed := a,
          kappa := self.kappa,
          nu := self.pool.nu
        } a1 s7
    let half ← tossed.half s6 a2 «over»
    let s8 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) half
        { «end» := tossed.SHORT }
    let v2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.pool.halves s8
    let s9 ← lift (Array.to_slice context)
    let s10 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) half
        { «end» := tossed.SHORT }
    let s11 ← lift (Array.to_slice context)
    let z ← tossed.call_secret s11 a
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s12 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
    let a4 ← tossed.node s9 s10 s12
    ok (a4,
      { self with pool := { self.pool with leaves := v1, halves := v2 } })
  else
    let (digest, cap) ←
      relation.commit
        {
          layout := self.setting.layout,
          context,
          seed := a,
          kappa := self.kappa,
          nu := self.pool.nu
        }
    let v2 ← alloc.vec.Vec.push self.pool.caps cap
    let s4 ← lift (Array.to_slice context)
    let a1 ← blocks.node self.setting.layout.block.digest s4 digest «over»
    ok (a1, { self with pool := { self.pool with caps := v2, leaves := v1 } })

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::draw]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.draw_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 4#usize) (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize) × glaze.draw.Draw) ((Array
    glaze_proof.field.Fp 4#usize) × glaze.draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, d))
  | some j =>
    let i ← glaze.params.P
    let (i1, d1) ← glaze.draw.Draw.below d i
    let f ← glaze_proof.field.Fp.new i1
    let a1 ← Array.update a j f
    ok (cont (iter1, a1, d1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::draw]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.draw_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 4#usize) (d : glaze.draw.Draw) :
  Result ((Array glaze_proof.field.Fp 4#usize) × glaze.draw.Draw)
  := do
  loop
    (fun (iter1, a1, d1) => listing.Lister.draw_loop0.body iter1 a1 d1)
    (iter, a, d)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::draw]: loop body 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.draw_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × glaze.draw.Draw) (alloc.vec.Vec (Array Std.U8
    32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (d1, s1) ← glaze.draw.Draw.fill d s
    let a1 := to_slice_mut_back s1
    let v1 := index_mut_back a1
    ok (cont (iter1, v1, d1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::draw]: loop 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.draw_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (d : glaze.draw.Draw) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v1, d1) => listing.Lister.draw_loop1.body iter1 v1 d1)
    (iter, v, d)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::draw]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.draw
  (self : listing.Lister) (sid : Array Std.U8 64#usize) (d : glaze.draw.Draw) :
  Result listing.Lister
  := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.coins
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U8)
      self.secret ()
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let (s2, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.key_seed ()
  let (d2, s3) ← glaze.draw.Draw.fill d1 s2
  let a1 := index_mut_back1 s3
  let v := index_mut_back s1
  let (a2, d3) ←
    listing.Lister.draw_loop0 { start := 0#usize, «end» := 4#usize }
      self.pool.nu d2
  let v1 ←
    listing.Lister.draw_loop1
      { start := 0#usize, «end» := self.setting.blocks } self.pool.seeds d3
  ok
    {
      self
        with
        coins := a,
        secret := v,
        key_seed := a1,
        pool := { self.pool with sid, seeds := v1, nu := a2 }
    }

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::roots]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.impl.roots_loop.body
  (layout : form.Layout) (a : Array Std.I32 128#usize)
  (sid : Array Std.U8 64#usize) (party : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array glaze_proof.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (entry : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, entry))
  | some b =>
    let i ← lift (UScalar.cast .U32 b)
    let context ← toss.context sid party i
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v b
    let (root, cap) ←
      relation.tossed.root
        { layout, context, seed := a2, kappa := a, nu := a1 }
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) root
        { «end» := tossed.SHORT }
    let entry1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s
    let v2 ← alloc.vec.Vec.push v1 cap
    ok (cont (iter1, v2, entry1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::roots]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.impl.roots_loop
  (iter : core.ops.range.Range Std.Usize) (layout : form.Layout)
  (a : Array Std.I32 128#usize) (sid : Array Std.U8 64#usize)
  (party : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a1 : Array glaze_proof.field.Fp 4#usize) (entry : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v2, entry1) => listing.Lister.impl.roots_loop.body layout a
      sid party v a1 iter1 v2 entry1)
    (iter, v1, entry)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::roots]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.impl.roots
  (self : listing.Lister) (sid : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.Roots
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self1.coins ()
    let s1 ← lift (Array.to_slice sid)
    let i ← lift (UScalar.cast .U16 self1.pool.party)
    let a ← lift (core.num.U16.to_le_bytes i)
    let s2 ← lift (Array.to_slice a)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let d ← glaze.draw.Draw.new (Rust.toStr "glaze-tossed/roots") s3
    let (s4, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self1.early ()
    let (d1, s5) ← glaze.draw.Draw.fill d s4
    let a1 := index_mut_back s5
    let self2 ← listing.Lister.draw { self1 with early := a1 } sid d1
    let size ← listing.Setting.rooted self2.setting
    let entry := alloc.vec.Vec.with_capacity Std.U8 size
    let v := alloc.vec.Vec.with_capacity Std.U8 size
    let (v1, entry1) ←
      listing.Lister.impl.roots_loop
        { start := 0#usize, «end» := self2.setting.blocks }
        self2.setting.layout self2.kappa sid self1.pool.party self2.pool.seeds
        self2.pool.caps self2.pool.nu entry
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self2.early ()
    let a2 ← tossed.early_commit sid self1.pool.party s6
    let s7 ← lift (Array.to_slice a2)
    let entry2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry1 s7
    let s8 := alloc.vec.Vec.deref entry2
    ct.open_slice core.marker.CopyU8 s8
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 entry2
    ok (core.result.Result.Ok entry2,
      {
        self2
          with
          turn := listing.Turn.Early,
          entry := v2,
          pool := { self2.pool with caps := v1, halves := v }
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::early]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.impl.early
  (self : listing.Lister) (roots : Slice Std.U8)
  (digest : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.Early
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let size ← listing.Setting.rooted self1.setting
    let i := Slice.len roots
    let i1 := alloc.vec.Vec.len self1.setting.set
    let i2 ← i1 * size
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Form (i = i2)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 ← size * self1.place
      let i4 ← self1.place + 1#usize
      let i5 ← size * i4
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) roots
          { start := i3, «end» := i5 }
      let s1 := alloc.vec.Vec.deref self1.entry
      let b ← moulin_mpc.channel.same s s1
      let r2 ← moulin_mpc.error.check moulin_mpc.error.Abort.OwnEntry b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 roots
        let s2 ← lift (Array.to_slice self1.early)
        let secret ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        let s3 := alloc.vec.Vec.deref secret
        ct.open_slice core.marker.CopyU8 s3
        ok (core.result.Result.Ok secret,
          { self1 with turn := listing.Turn.Seed, roots := v, digest })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::seed]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.seed_loop.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U8) (r : pool.Ready)
  (secrets : Slice Std.U8) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (opens : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (pool.Ready ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, opens))
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v p
    let i1 ← tossed.SECRET * p
    let i2 ← p + 1#usize
    let i3 ← tossed.SECRET * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) secrets { start := i1, «end» := i3 }
    let due ← tossed.early_commit r.sid i s
    let s1 ← lift (Array.to_slice due)
    let i4 ← p + 1#usize
    let i5 ← size * i4
    let i6 ← i5 - 64#usize
    let i7 ← p + 1#usize
    let i8 ← size * i7
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i6, «end» := i8 }
    let b ← moulin_mpc.channel.same s1 s2
    ok (cont (iter1, opens && b))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::seed]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.seed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (r : pool.Ready) (secrets : Slice Std.U8)
  (size : Std.Usize) (opens : Bool) :
  Result (pool.Ready × Bool)
  := do
  loop
    (fun (iter1, opens1) => listing.Lister.seed_loop.body v v1 r secrets size
      iter1 opens1)
    (iter, opens)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::seed]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.seed
  (self : listing.Lister) (secrets : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.Seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let size ← listing.Setting.rooted self1.setting
    let i := Slice.len secrets
    let i1 := alloc.vec.Vec.len self1.setting.set
    let i2 ← i1 * tossed.SECRET
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Form (i = i2)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 := alloc.vec.Vec.len self1.setting.set
      let (r2, opens) ←
        listing.Lister.seed_loop { start := 0#usize, «end» := i3 }
          self1.setting.set self1.roots self1.pool secrets size true
      let r3 ← moulin_mpc.error.check moulin_mpc.error.Abort.Opening opens
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s ← lift (Array.to_slice self1.setting.name)
        let a ← tossed.early self1.setting.group s self1.digest secrets
        ok (core.result.Result.Ok (),
          {
            self1
              with
              turn := listing.Turn.List, pool := { r2 with early := a }
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
        ok (r4, { self1 with pool := r2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::list]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.impl.list_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 65#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (l : form.Layout) (i3 : Std.Usize)
  (b : Bool) (i4 : Std.Usize) (t : listing.Turn) (a2 : Array Std.I32 128#usize)
  (a3 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 32#usize) (a5 : Array Std.U8 32#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec Std.U8) (a6 : Array Std.U8 64#usize) (r : pool.Ready)
  (entry : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (Array Std.U8 64#usize) × (Array Std.U8 65#usize) × Std.Usize
    × Std.Usize × Std.Usize × form.Layout × Std.Usize × Bool × Std.Usize ×
    listing.Turn × (Array Std.I32 128#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)
    × (Array Std.U8 64#usize) × pool.Ready × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize) × (Array Std.U8
    65#usize) × Std.Usize × Std.Usize × Std.Usize × form.Layout × Std.Usize ×
    Bool × Std.Usize × (Array Std.I32 128#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize)
    × pool.Ready × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (v, a, a1, i, i1, i2, l, i3, b, i4, a2, a3, v1, a4, a5, v2, v4,
      a6, r, entry))
  | some b1 =>
    let (a7, self) ←
      listing.Lister.block
        {
          setting :=
            {
              set := v,
              group := a,
              «name» := a1,
              blocks := i,
              per_block := i1,
              threshold := i2,
              layout := l,
              secret := i3,
              tossed := b
            },
          place := i4,
          turn := t,
          kappa := a2,
          coins := a3,
          secret := v1,
          key_seed := a4,
          early := a5,
          roots := v2,
          entry := v3,
          list := v4,
          digest := a6,
          pool := r
        } b1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a7
        { «end» := self.setting.layout.block.digest }
    let entry1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s
    ok (cont (iter1, self.setting.set, self.setting.group, self.setting.name,
      self.setting.blocks, self.setting.per_block, self.setting.threshold,
      self.setting.layout, self.setting.secret, self.setting.tossed,
      self.place, self.turn, self.kappa, self.coins, self.secret,
      self.key_seed, self.early, self.roots, self.entry, self.list,
      self.digest, self.pool, entry1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::list]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.impl.list_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 65#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (l : form.Layout) (i3 : Std.Usize)
  (b : Bool) (i4 : Std.Usize) (t : listing.Turn) (a2 : Array Std.I32 128#usize)
  (a3 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 32#usize) (a5 : Array Std.U8 32#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec Std.U8) (a6 : Array Std.U8 64#usize) (r : pool.Ready)
  (entry : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize) × (Array Std.U8
    65#usize) × Std.Usize × Std.Usize × Std.Usize × form.Layout × Std.Usize ×
    Bool × Std.Usize × (Array Std.I32 128#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize)
    × pool.Ready × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v5, a7, a8, i5, i6, i7, l1, i8, b1, i9, t1, a9, a10, v6, a11,
      a12, v7, v8, v9, a13, r1, entry1) => listing.Lister.impl.list_loop.body
      iter1 v5 a7 a8 i5 i6 i7 l1 i8 b1 i9 t1 a9 a10 v6 a11 a12 v7 v8 v9 a13 r1
      entry1)
    (iter, v, a, a1, i, i1, i2, l, i3, b, i4, t, a2, a3, v1, a4, a5, v2, v3,
      v4, a6, r, entry)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::list]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.impl.list
  (self : listing.Lister) (sid : Array Std.U8 64#usize)
  (shares : listing.Shares) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.List
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let quartets ← listing.Setting.quartets self1.setting
    let i := alloc.vec.Vec.len shares.mu
    let b : Bool ←
      if i = quartets
      then
        do
        let i1 := alloc.vec.Vec.len shares.e
        let i2 ← 4#usize * quartets
        ok (i1 = i2)
      else ok false
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let self2 ←
        if self1.setting.tossed
        then ok self1
        else
          do
          let s ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self1.coins
              ()
          let s1 ← lift (Array.to_slice sid)
          let i1 ← lift (UScalar.cast .U16 self1.pool.party)
          let a ← lift (core.num.U16.to_le_bytes i1)
          let s2 ← lift (Array.to_slice a)
          let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
          let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/list") s3
          listing.Lister.draw self1 sid d
      let (v, _) := core.mem.swap self2.pool.e shares.e
      let (v1, _) := core.mem.swap self2.pool.mu shares.mu
      let i1 ← listing.Setting.entry self2.setting
      let entry := alloc.vec.Vec.with_capacity Std.U8 i1
      let (v2, a, a1, i2, i3, i4, layout, i5, b1, i6, a2, a3, v3, a4, a5, v4,
        v5, a6, r2, entry1) ←
        listing.Lister.impl.list_loop
          { start := 0#usize, «end» := self2.setting.blocks } self2.setting.set
          self2.setting.group self2.setting.name self2.setting.blocks
          self2.setting.per_block self2.setting.threshold self2.setting.layout
          self2.setting.secret self2.setting.tossed self2.place self2.turn
          self2.kappa self2.coins self2.secret self2.key_seed self2.early
          self2.roots self2.entry self2.list self2.digest
          { self2.pool with e := v, mu := v1 } entry
      let context ← toss.context sid self1.pool.party listing.KEY_BLOCK
      let a7 ←
        keyblock.commit
          { layout, context, seed := a4, kappa := a2, nu := r2.nu }
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a7
          { «end» := layout.key.digest }
      let entry2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry1 s
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v3 ()
      let a8 ← listing.commitment sid self1.pool.party s1
      let s2 ← lift (Array.to_slice a8)
      let entry3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry2 s2
      let s3 := alloc.vec.Vec.deref entry3
      ct.open_slice core.marker.CopyU8 s3
      let v6 ← alloc.vec.CloneVec.clone core.clone.CloneU8 entry3
      ok (core.result.Result.Ok entry3,
        {
          setting :=
            {
              set := v2,
              group := a,
              «name» := a1,
              blocks := i2,
              per_block := i3,
              threshold := i4,
              layout,
              secret := i5,
              tossed := b1
            },
          place := i6,
          turn := listing.Turn.Toss,
          kappa := a2,
          coins := a3,
          secret := v3,
          key_seed := a4,
          early := a5,
          roots := v4,
          entry := v6,
          list := v5,
          digest := a6,
          pool := r2
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::toss]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.toss
  (self : listing.Lister) (list : Slice Std.U8)
  (digest : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort) ×
    listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.Toss
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let size ← listing.Setting.entry self1.setting
    let i := Slice.len list
    let i1 := alloc.vec.Vec.len self1.setting.set
    let i2 ← i1 * size
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Form (i = i2)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 ← size * self1.place
      let i4 ← self1.place + 1#usize
      let i5 ← size * i4
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) list
          { start := i3, «end» := i5 }
      let s1 := alloc.vec.Vec.deref self1.entry
      let b ← moulin_mpc.channel.same s s1
      let r2 ← moulin_mpc.error.check moulin_mpc.error.Abort.OwnEntry b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 list
        let s2 := alloc.vec.Vec.deref self1.secret
        let secret ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        let s3 := alloc.vec.Vec.deref secret
        ct.open_slice core.marker.CopyU8 s3
        ok (core.result.Result.Ok secret,
          { self1 with turn := listing.Turn.Link, list := v, digest })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::link::{impl core::ops::function::FnOnce<(glaze_joined::relation::Fail,), moulin_mpc::error::Abort> for glaze_joined::listing::{glaze_joined::listing::Lister}::link::{closure}}::call_once]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.link.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
  (c : listing.Lister.link.closure) (tupled_args : relation.Fail) :
  Result moulin_mpc.error.Abort
  := do
  ok moulin_mpc.error.Abort.Draw

/-- Trait implementation: [glaze_joined::listing::{glaze_joined::listing::Lister}::link::{impl core::ops::function::FnOnce<(glaze_joined::relation::Fail,), moulin_mpc::error::Abort> for glaze_joined::listing::{glaze_joined::listing::Lister}::link::{closure}}]
    Source: 'glaze/joined/src/listing.rs' -/
@[reducible]
def _root_.glaze_joined.listing.Lister.link.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort :
  core.ops.function.FnOnce listing.Lister.link.closure relation.Fail
  moulin_mpc.error.Abort := {
  call_once :=
    listing.Lister.link.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
}

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::link]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.link_loop.body
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (v1 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (shares : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec glaze_proof.field.Fp))
    ((alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v2, shares))
  | some g =>
    let i ← 4#usize * g
    let i1 ← 4#usize * g
    let i2 ← i1 + 4#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) v { start := i, «end» := i2 }
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) v1 g
    let a1 ← listing.link s a lambda
    let l ←
      ct.open (Array.Insts.CoreMarkerCopy 4#usize
        glaze_proof.field.Fp.Insts.CoreMarkerCopy) a1
    let v3 ← alloc.vec.Vec.push v2 l
    let s1 ← lift (Array.to_slice l)
    let shares1 ←
      alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
        shares s1
    ok (cont (iter1, v3, shares1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::link]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.link_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (v1 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (shares : alloc.vec.Vec glaze_proof.field.Fp) :
  Result ((alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec
    glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, v3, shares1) => listing.Lister.link_loop.body v v1 lambda
      iter1 v3 shares1)
    (iter, v2, shares)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::link]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.link
  (self : listing.Lister) (secrets : Slice Std.U8) :
  Result ((core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort) ×
    listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.Link
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self1.list
    let r1 ←
      listing.toss_seed self1.setting self1.pool.sid self1.digest s secrets
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let lambda ← toss.lambda val
      let i := alloc.vec.Vec.len self1.pool.e
      let shares := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
      let i1 := alloc.vec.Vec.len self1.pool.mu
      let (v, shares1) ←
        listing.Lister.link_loop { start := 0#usize, «end» := i1 } self1.pool.e
          self1.pool.mu self1.pool.own_links lambda shares
      let upsilon ← toss.upsilon val self1.pool.party
      let a ← keyblock.tie self1.kappa self1.pool.nu upsilon
      let tie ←
        ct.open (Array.Insts.CoreMarkerCopy 4#usize
          glaze_proof.field.Fp.Insts.CoreMarkerCopy) a
      let context ←
        toss.context self1.pool.sid self1.pool.party listing.KEY_BLOCK
      let a1 ← listing.key_binding val self1.pool.party tie
      let proof ←
        keyblock.prove
          {
            layout := self1.setting.layout,
            context,
            seed := self1.key_seed,
            kappa := self1.kappa,
            nu := self1.pool.nu
          } a1 upsilon
      let a2 ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) self1.key_seed
      let entry ← listing.write_four tie
      let r2 ←
        core.result.Result.map_err
          listing.Lister.link.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort
          proof ()
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 := alloc.vec.Vec.deref val1
        let entry1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s1
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            glaze_proof.field.Fp 4#usize)) self1.pool.ties self1.place
        let v1 := index_mut_back tie
        ok (core.result.Result.Ok (val, shares1, entry1),
          {
            self1
              with
              turn := listing.Turn.Settle,
              key_seed := a2,
              pool :=
                { self1.pool with toss := val, own_links := v, ties := v1 }
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U8 64#usize) × (alloc.vec.Vec glaze_proof.field.Fp) ×
            (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r3,
          {
            self1
              with
              key_seed := a2, pool := { self1.pool with own_links := v }
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × (alloc.vec.Vec glaze_proof.field.Fp) ×
          (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec glaze_proof.field.Fp) ×
        (alloc.vec.Vec Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::accepts]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.accepts
  (self : listing.Lister) (p : Std.Usize) (entry : Slice Std.U8) :
  Result (Bool × listing.Lister)
  := do
  let i ← listing.Setting.entry self.setting
  let i1 ← p + 1#usize
  let i2 ← i * i1
  let «end» ← i2 - 64#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) entry { «end» := listing.FOUR }
  let o ← listing.read_four s
  match o with
  | none => ok (false, self)
  | some tie =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.setting.set p
    let digest := Array.repeat 64#usize 0#u8
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
        { «end» := self.setting.layout.key.digest }
    let i3 ← «end» - self.setting.layout.key.digest
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.list { start := i3, «end» }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let context ← toss.context self.pool.sid party listing.KEY_BLOCK
    let binding ← listing.key_binding self.pool.toss party tie
    let upsilon ← toss.upsilon self.pool.toss party
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) self.pool.ties p
    let digest1 := index_mut_back s3
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
        { start := listing.FOUR }
    let b ←
      keyblock.verify self.setting.layout context digest1 binding upsilon tie
        s4
    let v := index_mut_back1 tie
    ok (b, { self with pool := { self.pool with ties := v } })

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::nodes]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.nodes
  (self : listing.Lister) (p : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  let i ← listing.Setting.entry self.setting
  let «at» ← i * p
  let i1 ← self.setting.layout.block.digest * self.setting.blocks
  let i2 ← «at» + i1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.list { start := «at», «end» := i2 }
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop body 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.settle_loop0.body
  (entries : Slice Std.U8) (tied : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : listing.Setting) (i : Std.Usize) (t : listing.Turn)
  (a : Array Std.I32 128#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (a8 : Array Std.U8 64#usize)
  (a9 : Array Std.U8 65#usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v5 : alloc.vec.Vec glaze_proof.field.Fp)
  (v6 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v7 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v8 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v10 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v11 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a10 : Array glaze_proof.field.Fp 4#usize) (a11 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v15 : alloc.vec.Vec Std.U8)
  (hold : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × listing.Setting ×
    Std.Usize × listing.Turn × (Array Std.I32 128#usize) × (Array Std.U8
    64#usize) × (alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize) × (Array
    Std.U8 32#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) × (Array Std.U8 64#usize)
    × (Array Std.U8 64#usize) × (Array Std.U8 64#usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize × (Array Std.U8 64#usize) × (Array Std.U8 65#usize)
    × Std.Usize × Std.Usize × (alloc.vec.Vec glaze_proof.field.Fp) ×
    (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec
    (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec
    (Array Std.U8 32#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Array glaze_proof.field.Fp
    4#usize) × (Array Std.U8 64#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × (alloc.vec.Vec Std.U8) × Bool) (listing.Setting × Std.Usize ×
    listing.Turn × (Array Std.I32 128#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)
    × (Array Std.U8 64#usize) × (Array Std.U8 64#usize) × (Array Std.U8
    64#usize) × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.Usize) × Std.Usize
    × (Array Std.U8 64#usize) × (Array Std.U8 65#usize) × Std.Usize × Std.Usize
    × (alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)) × (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (Array glaze_proof.field.Fp 4#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (s, i, t, a, a1, v, a2, a3, v1, v2, v3, a4, a5, a6, a7, v4, i1,
      a8, a9, i2, i3, v5, v6, v7, v8, v9, v10, v11, v12, v13, a10, a11, v14,
      v15, hold))
  | some i4 =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i4
    let i5 ← tied * p
    let i6 ← p + 1#usize
    let i7 ← tied * i6
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) entries { start := i5, «end» := i7 }
    let (b, self) ←
      listing.Lister.accepts
        {
          setting := s,
          place := i,
          turn := t,
          kappa := a,
          coins := a1,
          secret := v,
          key_seed := a2,
          early := a3,
          roots := v1,
          entry := v2,
          list := v3,
          digest := a4,
          pool :=
            {
              sid := a5,
              last := a6,
              toss := a7,
              set := v4,
              party := i1,
              group := a8,
              «name» := a9,
              blocks := i2,
              per_block := i3,
              e := v5,
              mu := v6,
              own_links := v7,
              links := v8,
              nodes := v9,
              ties := v10,
              seeds := v11,
              caps := v12,
              leaves := v13,
              nu := a10,
              early := a11,
              roots := v14,
              halves := v15
            }
        } p s1
    let v16 ← listing.Lister.nodes self p
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) self.pool.nodes p
    let v17 := index_mut_back v16
    ok (cont (iter1, self.setting, self.place, self.turn, self.kappa,
      self.coins, self.secret, self.key_seed, self.early, self.roots,
      self.entry, self.list, self.digest, self.pool.sid, self.pool.last,
      self.pool.toss, self.pool.set, self.pool.party, self.pool.group,
      self.pool.name, self.pool.blocks, self.pool.per_block, self.pool.e,
      self.pool.mu, self.pool.own_links, self.pool.links, v17, self.pool.ties,
      self.pool.seeds, self.pool.caps, self.pool.leaves, self.pool.nu,
      self.pool.early, self.pool.roots, self.pool.halves, hold && b))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop 0:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.settle_loop0
  (iter : core.ops.range.Range Std.Usize) (s : listing.Setting) (i : Std.Usize)
  (t : listing.Turn) (a : Array Std.I32 128#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (a8 : Array Std.U8 64#usize)
  (a9 : Array Std.U8 65#usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v5 : alloc.vec.Vec glaze_proof.field.Fp)
  (v6 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v7 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v8 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v10 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v11 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a10 : Array glaze_proof.field.Fp 4#usize) (a11 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v15 : alloc.vec.Vec Std.U8)
  (entries : Slice Std.U8) (tied : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (hold : Bool) :
  Result (listing.Setting × Std.Usize × listing.Turn × (Array Std.I32
    128#usize) × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (Array
    Std.U8 32#usize) × (Array Std.U8 32#usize) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize) × (Array Std.U8 64#usize) × (Array Std.U8 64#usize)
    × (alloc.vec.Vec Std.Usize) × Std.Usize × (Array Std.U8 64#usize) × (Array
    Std.U8 65#usize) × Std.Usize × Std.Usize × (alloc.vec.Vec
    glaze_proof.field.Fp) × (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)) × (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) ×
    (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Array
    glaze_proof.field.Fp 4#usize) × (Array Std.U8 64#usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, s1, i4, t1, a12, a13, v16, a14, a15, v17, v18, v19, a16, a17,
      a18, a19, v20, i5, a20, a21, i6, i7, v21, v22, v23, v24, v25, v26, v27,
      v28, v29, a22, a23, v30, v31, hold1) => listing.Lister.settle_loop0.body
      entries tied places iter1 s1 i4 t1 a12 a13 v16 a14 a15 v17 v18 v19 a16
      a17 a18 a19 v20 i5 a20 a21 i6 i7 v21 v22 v23 v24 v25 v26 v27 v28 v29 a22
      a23 v30 v31 hold1)
    (iter, s, i, t, a, a1, v, a2, a3, v1, v2, v3, a4, a5, a6, a7, v4, i1, a8,
      a9, i2, i3, v5, v6, v7, v8, v9, v10, v11, v12, v13, a10, a11, v14, v15,
      hold)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop body 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.settle_loop1.body
  (v : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 65#usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (l : form.Layout) (i3 : Std.Usize) (i4 : Std.Usize)
  (t : listing.Turn) (a2 : Array Std.I32 128#usize)
  (a3 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 32#usize) (a5 : Array Std.U8 32#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec Std.U8) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (a8 : Array Std.U8 64#usize)
  (a9 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (a10 : Array Std.U8 64#usize) (a11 : Array Std.U8 65#usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (v6 : alloc.vec.Vec glaze_proof.field.Fp)
  (v7 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v8 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v9 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v10 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v11 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a12 : Array glaze_proof.field.Fp 4#usize) (a13 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v15 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v16)
  | some p =>
    let v17 ←
      listing.Lister.nodes
        {
          setting :=
            {
              set := v,
              group := a,
              «name» := a1,
              blocks := i,
              per_block := i1,
              threshold := i2,
              layout := l,
              secret := i3,
              tossed := true
            },
          place := i4,
          turn := t,
          kappa := a2,
          coins := a3,
          secret := v1,
          key_seed := a4,
          early := a5,
          roots := v2,
          entry := v3,
          list := v4,
          digest := a6,
          pool :=
            {
              sid := a7,
              last := a8,
              toss := a9,
              set := v5,
              party := i5,
              group := a10,
              «name» := a11,
              blocks := i6,
              per_block := i7,
              e := v6,
              mu := v7,
              own_links := v8,
              links := v9,
              nodes := v16,
              ties := v10,
              seeds := v11,
              caps := v12,
              leaves := v13,
              nu := a12,
              early := a13,
              roots := v14,
              halves := v15
            }
        } p
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v16 p
    let v18 := index_mut_back v17
    ok (cont (iter1, v18))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop 1:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.settle_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 65#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (l : form.Layout) (i3 : Std.Usize)
  (i4 : Std.Usize) (t : listing.Turn) (a2 : Array Std.I32 128#usize)
  (a3 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 32#usize) (a5 : Array Std.U8 32#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec Std.U8) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (a8 : Array Std.U8 64#usize)
  (a9 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (a10 : Array Std.U8 64#usize) (a11 : Array Std.U8 65#usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (v6 : alloc.vec.Vec glaze_proof.field.Fp)
  (v7 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v8 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v9 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v11 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v12 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a12 : Array glaze_proof.field.Fp 4#usize) (a13 : Array Std.U8 64#usize)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v16 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v17) => listing.Lister.settle_loop1.body v a a1 i i1 i2 l i3
      i4 t a2 a3 v1 a4 a5 v2 v3 v4 a6 a7 a8 a9 v5 i5 a10 a11 i6 i7 v6 v7 v8 v9
      v11 v12 v13 v14 a12 a13 v15 v16 iter1 v17)
    (iter, v10)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop body 2:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.settle_loop2.body
  (v : alloc.vec.Vec Std.U8) (places : alloc.vec.Vec Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let i2 ← size * i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let i4 ← i3 + 1#usize
    let i5 ← size * i4
    let i6 ← i5 - 64#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i2, «end» := i6 }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v1 i7
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop 2:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.settle_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v2) => listing.Lister.settle_loop2.body v places size iter1
      v2)
    (iter, v1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop body 3:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.settle_loop3.body
  (links : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some g =>
    let i ← 4#usize * g
    let f ← Slice.index_usize links i
    let i1 ← 4#usize * g
    let i2 ← i1 + 1#usize
    let f1 ← Slice.index_usize links i2
    let i3 ← 4#usize * g
    let i4 ← i3 + 2#usize
    let f2 ← Slice.index_usize links i4
    let i5 ← 4#usize * g
    let i6 ← i5 + 3#usize
    let f3 ← Slice.index_usize links i6
    let v1 ←
      alloc.vec.Vec.push v (Array.make 4#usize [ f, f1, f2, f3 ] : Array
        glaze_proof.field.Fp 4#usize)
    ok (cont (iter1, v1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop 3:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.settle_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (links : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  loop
    (fun (iter1, v1) => listing.Lister.settle_loop3.body links iter1 v1)
    (iter, v)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop body 4:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.listing.Lister.settle_loop4.body
  (links : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some g =>
    let i ← 4#usize * g
    let f ← Slice.index_usize links i
    let i1 ← 4#usize * g
    let i2 ← i1 + 1#usize
    let f1 ← Slice.index_usize links i2
    let i3 ← 4#usize * g
    let i4 ← i3 + 2#usize
    let f2 ← Slice.index_usize links i4
    let i5 ← 4#usize * g
    let i6 ← i5 + 3#usize
    let f3 ← Slice.index_usize links i6
    let v1 ←
      alloc.vec.Vec.push v (Array.make 4#usize [ f, f1, f2, f3 ] : Array
        glaze_proof.field.Fp 4#usize)
    ok (cont (iter1, v1))

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]: loop 4:
    Source: 'glaze/joined/src/listing.rs' -/
@[rust_loop]
def _root_.glaze_joined.listing.Lister.settle_loop4
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (links : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  loop
    (fun (iter1, v1) => listing.Lister.settle_loop4.body links iter1 v1)
    (iter, v)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::settle]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.settle
  (self : listing.Lister) (links : Slice glaze_proof.field.Fp)
  (entries : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.Settle
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let members := alloc.vec.Vec.len self1.setting.set
    let tied ← listing.Setting.tied self1.setting
    let i := Slice.len links
    let i1 := alloc.vec.Vec.len self1.pool.e
    let b : Bool ←
      if i = i1
      then do
           let i2 := Slice.len entries
           let i3 ← members * tied
           ok (i2 = i3)
      else ok false
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Form b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let places ← blocks.verified self1.place members self1.setting.threshold
      let i2 := alloc.vec.Vec.len places
      let (s, i3, t, a, a1, v, a2, a3, v1, v2, v3, a4, a5, a6, a7, v4, i4, a8,
        a9, i5, i6, v5, v6, v7, v8, v9, v10, v11, v12, v13, a10, a11, v14, v15,
        hold) ←
        listing.Lister.settle_loop0 { start := 0#usize, «end» := i2 }
          self1.setting self1.place self1.turn self1.kappa self1.coins
          self1.secret self1.key_seed self1.early self1.roots self1.entry
          self1.list self1.digest self1.pool.sid self1.pool.last
          self1.pool.toss self1.pool.set self1.pool.party self1.pool.group
          self1.pool.name self1.pool.blocks self1.pool.per_block self1.pool.e
          self1.pool.mu self1.pool.own_links self1.pool.links self1.pool.nodes
          self1.pool.ties self1.pool.seeds self1.pool.caps self1.pool.leaves
          self1.pool.nu self1.pool.early self1.pool.roots self1.pool.halves
          entries tied places true
      let r2 ← moulin_mpc.error.check moulin_mpc.error.Abort.Opening hold
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v16 ←
          listing.Lister.nodes
            {
              setting := s,
              place := i3,
              turn := t,
              kappa := a,
              coins := a1,
              secret := v,
              key_seed := a2,
              early := a3,
              roots := v1,
              entry := v2,
              list := v3,
              digest := a4,
              pool :=
                {
                  sid := a5,
                  last := a6,
                  toss := a7,
                  set := v4,
                  party := i4,
                  group := a8,
                  «name» := a9,
                  blocks := i5,
                  per_block := i6,
                  e := v5,
                  mu := v6,
                  own_links := v7,
                  links := v8,
                  nodes := v9,
                  ties := v10,
                  seeds := v11,
                  caps := v12,
                  leaves := v13,
                  nu := a10,
                  early := a11,
                  roots := v14,
                  halves := v15
                }
            } i3
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v9 i3
        if s.tossed
        then
          let size ← listing.Setting.rooted s
          let v17 := index_mut_back v16
          let v18 ←
            listing.Lister.settle_loop1 { start := 0#usize, «end» := members }
              s.set s.group s.name s.blocks s.per_block s.threshold s.layout
              s.secret i3 t a a1 v a2 a3 v1 v2 v3 a4 a5 a6 a7 v4 i4 a8 a9 i5 i6
              v5 v6 v7 v8 v17 v10 v11 v12 v13 a10 a11 v14 v15
          let i7 := alloc.vec.Vec.len places
          let v19 ←
            listing.Lister.settle_loop2 { start := 0#usize, «end» := i7 } v1
              v14 places size
          let i8 := Slice.len links
          let i9 ← i8 / 4#usize
          let v20 ←
            listing.Lister.settle_loop3 { start := 0#usize, «end» := i9 } v8
              links
          ok (core.result.Result.Ok (),
            {
              setting := s,
              place := i3,
              turn := listing.Turn.Ready,
              kappa := a,
              coins := a1,
              secret := v,
              key_seed := a2,
              early := a3,
              roots := (alloc.vec.Vec.new Std.U8),
              entry := v2,
              list := (alloc.vec.Vec.new Std.U8),
              digest := a4,
              pool :=
                {
                  sid := a5,
                  last := a6,
                  toss := a7,
                  set := v4,
                  party := i4,
                  group := a8,
                  «name» := a9,
                  blocks := i5,
                  per_block := i6,
                  e := v5,
                  mu := v6,
                  own_links := v7,
                  links := v20,
                  nodes := v18,
                  ties := v10,
                  seeds := v11,
                  caps := v12,
                  leaves := v13,
                  nu := a10,
                  early := a11,
                  roots := v19,
                  halves := v15
                }
            })
        else
          let i7 := Slice.len links
          let i8 ← i7 / 4#usize
          let v17 := index_mut_back v16
          let v18 ←
            listing.Lister.settle_loop4 { start := 0#usize, «end» := i8 } v8
              links
          ok (core.result.Result.Ok (),
            {
              setting := s,
              place := i3,
              turn := listing.Turn.Ready,
              kappa := a,
              coins := a1,
              secret := v,
              key_seed := a2,
              early := a3,
              roots := v1,
              entry := v2,
              list := (alloc.vec.Vec.new Std.U8),
              digest := a4,
              pool :=
                {
                  sid := a5,
                  last := a6,
                  toss := a7,
                  set := v4,
                  party := i4,
                  group := a8,
                  «name» := a9,
                  blocks := i5,
                  per_block := i6,
                  e := v5,
                  mu := v6,
                  own_links := v7,
                  links := v18,
                  nodes := v17,
                  ties := v10,
                  seeds := v11,
                  caps := v12,
                  leaves := v13,
                  nu := a10,
                  early := a11,
                  roots := v14,
                  halves := v15
                }
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
        ok (r3,
          {
            setting := s,
            place := i3,
            turn := t,
            kappa := a,
            coins := a1,
            secret := v,
            key_seed := a2,
            early := a3,
            roots := v1,
            entry := v2,
            list := v3,
            digest := a4,
            pool :=
              {
                sid := a5,
                last := a6,
                toss := a7,
                set := v4,
                party := i4,
                group := a8,
                «name» := a9,
                blocks := i5,
                per_block := i6,
                e := v5,
                mu := v6,
                own_links := v7,
                links := v8,
                nodes := v9,
                ties := v10,
                seeds := v11,
                caps := v12,
                leaves := v13,
                nu := a10,
                early := a11,
                roots := v14,
                halves := v15
              }
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1)

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::ready]:
    Source: 'glaze/joined/src/listing.rs' -/
def _root_.glaze_joined.listing.Lister.ready
  (self : listing.Lister) (last : Array Std.U8 64#usize) :
  Result ((core.result.Result pool.Ready moulin_mpc.error.Abort) ×
    listing.Lister)
  := do
  let (r, self1) ← listing.Lister.take self listing.Turn.Ready
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← pool.Ready.empty self1.setting self1.place
    let (pool1, r2) := core.mem.replace self1.pool r1
    ok (core.result.Result.Ok { pool1 with last }, { self1 with pool := r2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Ready (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1)

end glaze_joined
