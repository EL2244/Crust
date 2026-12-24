-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Audit
import Rust.FrazilRobust.Funs.Batch
import Rust.FrazilRobust.Funs.Case
import Rust.FrazilRobust.Funs.Commit
import Rust.FrazilRobust.Funs.Dead
import Rust.FrazilRobust.Funs.Draw
import Rust.FrazilRobust.Funs.Holder
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Rebuild
import Rust.FrazilRobust.Funs.Rule
import Rust.FrazilRobust.Funs.Stock
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::ahead::STACK]
    Source: 'frazil-robust/src/ahead.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.ahead.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [frazil_robust::ahead::lanes]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.lanes_loop.body
  (x : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len x
    let i1 ← i / m
    let i2 ← i1 * c
    let i3 ← i2 + «at»
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i3 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := count }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
    ok (cont (iter1, out1))

/-- [frazil_robust::ahead::lanes]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (m : Std.Usize)
  («at» : Std.Usize) (count : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => ahead.lanes_loop.body x m «at» count iter1 out1)
    (iter, out)

/-- [frazil_robust::ahead::lanes]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.lanes
  (x : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← m * count
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  ahead.lanes_loop { start := 0#usize, «end» := m } x m «at» count out

/-- [frazil_robust::ahead::tested]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.tested
  (taken : core.result.Result Unit seed_engine.Abort) : Result Bool := do
  match taken with
  | core.result.Result.Ok _ => ok false
  | core.result.Result.Err a =>
    match a with
    | seed_engine.Abort.Malformed => ok false
    | seed_engine.Abort.Order => ok false
    | seed_engine.Abort.Used => ok false
    | seed_engine.Abort.Test => ok true

/-- [frazil_robust::ahead::read]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.read_loop.body
  (run : seed_engine.run.Run)
  (reads : Slice (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rho : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rho)
  | some i =>
    let (w, _, _) ← Slice.index_usize reads i
    let s ← seed_engine.run.Run.wide run w
    let (_, i1, _) ← Slice.index_usize reads i
    let (_, _, i2) ← Slice.index_usize reads i
    let v ← ahead.lanes s m i1 i2
    let rho1 ← alloc.vec.Vec.push rho v
    ok (cont (iter1, rho1))

/-- [frazil_robust::ahead::read]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.read_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (reads : Slice (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (m : Std.Usize) (rho : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, rho1) => ahead.read_loop.body run reads m iter1 rho1)
    (iter, rho)

/-- [frazil_robust::ahead::read]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.read
  (run : seed_engine.run.Run)
  (reads : Slice (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (m : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len reads
  let rho := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i
  let i1 := Slice.len reads
  ahead.read_loop { start := 0#usize, «end» := i1 } run reads m rho

/-- [frazil_robust::ahead::describe]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.describe
  (place : Option ahead.Nonce)
  (t : (batch.Layout × items.Source × seed_engine.run.Run))
  (p : (Std.Usize × Std.Usize)) (rho : Slice (alloc.vec.Vec Std.U64)) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Option ahead.Nonce))
  := do
  let (layout, source, run) := t
  let (a, m) := p
  match place with
  | none => ok (core.result.Result.Ok (), none)
  | some nonce =>
    let v ←
      batch.Layout.describe seed_engine.run.Run.Insts.Frazil_robustBatchReplies
        layout source run a
    let s := alloc.vec.Vec.deref v
    let r ← batch.nonce m s rho
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (), some
        { nonce with x := val, described := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, some { nonce with described := v })

/-- [frazil_robust::ahead::own_keys]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.own_keys_loop.body
  (p : frazil.profile.Profile) (b : seed_engine.firm.tally.Birth)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b1 : Bool)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wants : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want)) (alloc.vec.Vec frazil.sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wants)
  | some a2 =>
    let «at» ←
      commit.At.new p
        {
          birth := b,
          order :=
            { attempts := i, kits := i1, coins := i2, short := b1, late := a },
          rid := a1,
          slots := i3
        } a2
    let b2 ← commit.At.sends «at» 1#usize me
    if b2
    then
      let v ← commit.At.keys_of «at» me
      let s := alloc.vec.Vec.deref v
      let wants1 ←
        alloc.vec.Vec.extend_from_slice
          frazil.sources.Want.Insts.CoreCloneClone wants s
      ok (cont (iter1, wants1))
    else ok (cont (iter1, wants))

/-- [frazil_robust::ahead::own_keys]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.own_keys_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (b : seed_engine.firm.tally.Birth) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (b1 : Bool) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.Usize) (me : Std.Usize)
  (wants : alloc.vec.Vec frazil.sources.Want) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  loop
    (fun (iter1, wants1) => ahead.own_keys_loop.body p b i i1 i2 b1 a a1 i3 me
      iter1 wants1)
    (iter, wants)

/-- [frazil_robust::ahead::own_keys]:
    Source: 'frazil-robust/src/ahead.rs' -/
@[reducible]
def _root_.frazil_robust.ahead.own_keys
  (p : frazil.profile.Profile) (source : items.Source) (me : Std.Usize) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  ahead.own_keys_loop { start := 0#usize, «end» := source.order.attempts } p
    source.birth source.order.attempts source.order.kits source.order.coins
    source.order.short source.order.late source.rid source.slots me
    (alloc.vec.Vec.new frazil.sources.Want)

/-- [frazil_robust::ahead::fresh]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.fresh
  (drawn : draw.OfAttempt) (keys : Slice seed_engine.k.K) :
  Result (ahead.Nonce × draw.OfAttempt)
  := do
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U64)
  let (oa, drawn1) ←
    core.mem.take draw.OfAttempt.Insts.CoreDefaultDefault drawn
  let v ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone keys
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let z2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U8)
  let a := Array.repeat 32#usize 0#u8
  let z3 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  ok
    ({
       x := z,
       drawn := oa,
       described := (alloc.vec.Vec.new Std.U8),
       keys := z1,
       message := z2,
       salt := z3
     }, drawn1)

/-- [frazil_robust::ahead::nonces]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.nonces_loop.body
  (p : frazil.profile.Profile) (source : items.Source) (me : Std.Usize)
  (keys : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (drawn : Slice draw.OfAttempt) (out : alloc.vec.Vec (Option ahead.Nonce))
  («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    draw.OfAttempt) × (alloc.vec.Vec (Option ahead.Nonce)) × Std.Usize)
    ((alloc.vec.Vec (Option ahead.Nonce)) × (Slice draw.OfAttempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, drawn))
  | some a =>
    let i ← Array.index_usize p.panels 1#usize
    let a1 ← commit.At.new p source a
    let b ← commit.At.sends a1 1#usize me
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let count ← i * i1
    let (oa, index_mut_back) ← Slice.index_mut_usize drawn a
    let i2 ← «from» + count
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) keys { start := «from», «end» := i2 }
    let (n, oa1) ← ahead.fresh oa s
    let out1 ← alloc.vec.Vec.push out (some n)
    let from1 ← «from» + count
    let s1 := index_mut_back oa1
    ok (cont (iter1, s1, out1, from1))

/-- [frazil_robust::ahead::nonces]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.nonces_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (source : items.Source) (me : Std.Usize) (drawn : Slice draw.OfAttempt)
  (keys : Slice seed_engine.k.K) (out : alloc.vec.Vec (Option ahead.Nonce))
  («from» : Std.Usize) :
  Result ((alloc.vec.Vec (Option ahead.Nonce)) × (Slice draw.OfAttempt))
  := do
  loop
    (fun (iter1, drawn1, out1, from1) => ahead.nonces_loop.body p source me
      keys iter1 drawn1 out1 from1)
    (iter, drawn, out, «from»)

/-- [frazil_robust::ahead::nonces]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.nonces
  (p : frazil.profile.Profile) (source : items.Source) (me : Std.Usize)
  (drawn : Slice draw.OfAttempt) (keys : Slice seed_engine.k.K) :
  Result ((alloc.vec.Vec (Option ahead.Nonce)) × (Slice draw.OfAttempt))
  := do
  let i := Slice.len drawn
  let out := alloc.vec.Vec.with_capacity (Option ahead.Nonce) i
  let i1 := Slice.len drawn
  ahead.nonces_loop { start := 0#usize, «end» := i1 } p source me drawn keys
    out 0#usize

/-- [frazil_robust::ahead::unmasked]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.unmasked_loop.body
  (kits : Slice draw.OfKit) (slots : Std.Usize) (s : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← i % count
    let i2 ← slots * i1
    let i3 ← i2 + s
    let i4 ← i / count
    let ok1 ← Slice.index_usize kits i3
    let i5 ← Array.index_usize ok1.scaled i4
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← core.num.U64.wrapping_neg i6
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sum
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let v1 := index_mut_back i7
    let sum1 := deref_mut_back v1
    ok (cont (iter1, sum1))

/-- [frazil_robust::ahead::unmasked]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.unmasked_loop
  (iter : core.ops.range.Range Std.Usize) (kits : Slice draw.OfKit)
  (slots : Std.Usize) (s : Std.Usize) (count : Std.Usize)
  (sum : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sum1) => ahead.unmasked_loop.body kits slots s count iter1
      sum1)
    (iter, sum)

/-- [frazil_robust::ahead::unmasked]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.unmasked
  (kits : Slice draw.OfKit) (p : (Std.Usize × Std.Usize)) (m : Std.Usize)
  (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let (slots, s) := p
  let i ← m * count
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let sum ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← m * count
  ahead.unmasked_loop { start := 0#usize, «end» := i1 } kits slots s count sum

/-- [frazil_robust::ahead::add_plain]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.add_plain_loop.body
  (drawn : Slice Std.U64) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Slice.index_usize sum k
    let i1 ← Slice.index_usize drawn k
    let i2 ← lift (core.num.U64.wrapping_mul i1 weight)
    let i3 ← lift (core.num.U64.wrapping_add i i2)
    let s ← Slice.update sum k i3
    ok (cont (iter1, s))

/-- [frazil_robust::ahead::add_plain]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.add_plain_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (drawn : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => ahead.add_plain_loop.body drawn weight iter1 sum1)
    (iter, sum)

/-- [frazil_robust::ahead::add_plain]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.add_plain
  (sum : Slice Std.U64) (drawn : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len sum
  ahead.add_plain_loop { start := 0#usize, «end» := i } sum drawn weight

/-- [frazil_robust::ahead::add_lift]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.add_lift
  (run : seed_engine.run.Run) (lift1 : frazil.batch.Lift) (weight : Std.U64)
  (sum : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let drawn ← seed_engine.run.Run.wide run lift1.drawn
  match lift1.square with
  | none => ahead.add_plain sum drawn weight
  | some x =>
    match lift1.kept with
    | none =>
      let s ← seed_engine.run.Run.public_wide run x
      seed_engine.lifts.add_even sum drawn s none weight
    | some p =>
      let s ← seed_engine.run.Run.public_wide run x
      let s1 ← seed_engine.run.Run.public_bits run p
      seed_engine.lifts.add_even sum drawn s (some s1) weight

/-- [frazil_robust::ahead::add_lifts]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.add_lifts_loop.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec frazil.batch.Lift)
  (v1 : alloc.vec.Vec frazil.batch.Lift) (w : seed_engine.program.Wire)
  (p : seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (v3 : alloc.vec.Vec seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (lift1, weight) ←
      batch.weighed
        {
          circle := v,
          low := v1,
          covered := w,
          shown := p,
          verdicts := v2,
          opened := v3
        } i
    let sum1 ← ahead.add_lift run lift1 weight sum
    ok (cont (iter1, sum1))

/-- [frazil_robust::ahead::add_lifts]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.add_lifts_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec frazil.batch.Lift) (v1 : alloc.vec.Vec frazil.batch.Lift)
  (w : seed_engine.program.Wire) (p : seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (v3 : alloc.vec.Vec seed_engine.program.Public) (sum : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => ahead.add_lifts_loop.body run v v1 w p v2 v3 iter1
      sum1)
    (iter, sum)

/-- [frazil_robust::ahead::add_lifts]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.add_lifts
  (run : seed_engine.run.Run) (l : frazil.batch.Kits) (sum : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := alloc.vec.Vec.len l.circle
  let i1 := alloc.vec.Vec.len l.low
  let i2 ← i + i1
  ahead.add_lifts_loop { start := 0#usize, «end» := i2 } run l.circle 
    l.low l.covered l.shown l.verdicts l.opened sum

/-- [frazil_robust::ahead::commit_to]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.commit_to
  (place : Option ahead.Nonce) (t : (frazil.key.Group × commit.At × Std.Usize))
  (coins : Array Std.U8 64#usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((Option ahead.Nonce) × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (group, «at», me) := t
  match place with
  | none => ok (none, leaves)
  | some n =>
    let b ← commit.At.sends «at» 1#usize me
    if b
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) n.x
      let s := alloc.vec.Vec.deref v
      let first ← commit.At.part «at» group.profile 0#usize me s
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) n.x
      let s1 := alloc.vec.Vec.deref v1
      let second ← commit.At.part «at» group.profile 1#usize me s1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first
      let s2 := alloc.vec.Vec.deref v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second
      let s3 := alloc.vec.Vec.deref v3
      let s4 := alloc.vec.Vec.deref n.drawn.mask
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) n.keys
      let s5 := alloc.vec.Vec.deref v4
      let z ← commit.At.form «at» group me (s2, s3, s4) s5
      let i ← lift (UScalar.cast .U16 «at».index)
      let index ← lift (core.num.U16.to_le_bytes i)
      let s6 ← lift (Array.to_slice coins)
      let s7 ← lift (Array.to_slice «at».rid)
      let s8 ← lift (Array.to_slice index)
      let i1 ← lift (UScalar.cast .U8 me)
      let s9 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
      let s10 ← lift (Array.to_slice (Array.make 4#usize [ s6, s7, s8, s9 ]))
      let s11 ← seed_engine.hash.oracle (Rust.toStr "frazil-robust/salt") s10
      let (a, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) n.salt
      let (s12, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let (_, s13) ← mldsa.keccak.Stream.squeeze s11 s12
      let a1 := index_mut_back s13
      let z1 := deref_mut_back a1
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z1
      let s14 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s15 := alloc.vec.Vec.deref v5
      let a3 ← commit.At.leaf «at» me s14 s15
      let leaves1 ← alloc.vec.Vec.push leaves a3
      ok (some { n with message := z, salt := z1 }, leaves1)
    else ok (place, leaves)

/-- [frazil_robust::ahead::point]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.point_loop.body
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len planes
    let i1 ← c * i
    let i2 ← i1 / m
    let i3 ← «at» / 64#usize
    let i4 ← i2 + i3
    let i5 ← Slice.index_usize planes i4
    let i6 ← «at» % 64#usize
    let i7 ← i5 >>> i6
    let i8 ← lift (i7 &&& 1#u64)
    let i9 ← lift (UScalar.cast .U8 i8)
    let i10 ← i9 <<< c
    let out1 ← lift (out ||| i10)
    ok (cont (iter1, out1))

/-- [frazil_robust::ahead::point]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.point_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (m : Std.Usize) («at» : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => ahead.point_loop.body planes m «at» iter1 out1)
    (iter, out)

/-- [frazil_robust::ahead::point]:
    Source: 'frazil-robust/src/ahead.rs' -/
@[reducible]
def _root_.frazil_robust.ahead.point
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize) :
  Result Std.U8
  := do
  ahead.point_loop { start := 0#usize, «end» := m } planes m «at» 0#u8

/-- [frazil_robust::ahead::kit]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.kit_loop.body
  (m : Std.Usize) (run : seed_engine.run.Run) (l : frazil.batch.Kits)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some j =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.verdicts j
    let s ← seed_engine.run.Run.bits run w
    let i ← ahead.point s m «at»
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        bits j
    let bits1 := index_mut_back i
    ok (cont (iter1, bits1))

/-- [frazil_robust::ahead::kit]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.kit_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (run : seed_engine.run.Run) (l : frazil.batch.Kits) («at» : Std.Usize)
  (bits : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bits1) => ahead.kit_loop.body m run l «at» iter1 bits1)
    (iter, bits)

/-- [frazil_robust::ahead::kit]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.kit
  (p : frazil.profile.Profile) (m : Std.Usize)
  (t : (batch.Layout × items.Source × seed_engine.run.Run)) (y : Std.Usize) :
  Result items.Kit
  := do
  let (layout, source, run) := t
  let i ← items.Source.slot source y
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.batch.Kits) layout.kits i
  let «at» ← y / source.slots
  let i1 ← frazil.profile.Profile.cells p
  let bits ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← frazil.profile.Profile.cells p
  let bits1 ←
    ahead.kit_loop { start := 0#usize, «end» := i2 } m run l «at» bits
  let t1 ←
    batch.Layout.told seed_engine.run.Run.Insts.Frazil_robustBatchReplies
      layout source run y
  ok { mask := 0#u64, bits := bits1, told := t1 }

/-- [frazil_robust::ahead::masked]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.masked
  (modulus : frazil.draw.Modulus) («from» : items.Kit) (mask : Std.U64) :
  Result ((items.Kit × stock.Mark) × items.Kit)
  := do
  let i ← lift (UScalar.cast .U64 «from».told.shown)
  let i1 ← 1#u64 <<< frazil.profile.CIRCLE
  let i2 ← frazil.draw.Modulus.scaled modulus i i1
  let mask1 ← frazil.draw.Modulus.add modulus mask i2
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) «from».bits
  ok (({ «from» with mask := mask1, bits := v }, stock.Mark.Free),
    { «from» with bits := v1 })

/-- [frazil_robust::ahead::lay]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.lay_loop.body
  (c : Std.Usize) (oa : draw.OfAttempt) (iter : core.ops.range.Range Std.Usize)
  (minus : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done minus)
  | some i =>
    let i1 ← 256#usize * c
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
        oa.r i2
    let i4 ← core.num.U64.wrapping_neg i3
    let s ← Slice.update minus i i4
    ok (cont (iter1, s))

/-- [frazil_robust::ahead::lay]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.lay_loop
  (iter : core.ops.range.Range Std.Usize) (c : Std.Usize)
  (minus : Slice Std.U64) (oa : draw.OfAttempt) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, minus1) => ahead.lay_loop.body c oa iter1 minus1)
    (iter, minus)

/-- [frazil_robust::ahead::lay]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.lay
  (place : Option ahead.Nonce) (c : Std.Usize) (x : Slice Std.U64)
  (minus : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  match place with
  | none => ok (x, minus)
  | some n =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) n.x
    let i ← frazil.profile.BOTH * c
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v { start := i }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := frazil.profile.BOTH }
    let x1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 x s1
    let minus1 ←
      ahead.lay_loop { start := 0#usize, «end» := 256#usize } c minus n.drawn
    ok (x1, minus1)

/-- [frazil_robust::ahead::blanked]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.blanked_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let out1 := index_mut_back 0#u8
    ok (cont (iter1, out1))

/-- [frazil_robust::ahead::blanked]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.blanked_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.blanked_loop.body iter1 out1)
    (iter, out)

/-- [frazil_robust::ahead::blanked]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.blanked
  (reply : Slice Std.U8) (cut : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 reply
  let i := alloc.vec.Vec.len out
  ahead.blanked_loop { start := cut, «end» := i } out

/-- [frazil_robust::ahead::all_shown]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.all_shown_loop.body
  (opening : batch.Opening) (source : items.Source) (run : seed_engine.run.Run)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ←
      batch.Opening.shown seed_engine.run.Run.Insts.Frazil_robustBatchReplies
        opening source run a
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [frazil_robust::ahead::all_shown]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.all_shown_loop
  (iter : core.ops.range.Range Std.Usize) (opening : batch.Opening)
  (source : items.Source) (run : seed_engine.run.Run)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => ahead.all_shown_loop.body opening source run iter1
      out1)
    (iter, out)

/-- [frazil_robust::ahead::all_shown]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.all_shown
  (opening : batch.Opening) (source : items.Source) (run : seed_engine.run.Run)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) count
  ahead.all_shown_loop { start := 0#usize, «end» := count } opening source run
    out

/-- [frazil_robust::ahead::open_one]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.open_one
  (n : ahead.Nonce) (t : (frazil.profile.Profile × commit.At × Std.Usize))
  (audited : Bool) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (p, «at», me) := t
  if audited
  then
    let b ← commit.At.sends «at» 1#usize me
    if b
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) n.x
      let s := alloc.vec.Vec.deref v
      let first ← commit.At.part «at» p 0#usize me s
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) n.x
      let s1 := alloc.vec.Vec.deref v1
      let second ← commit.At.part «at» p 1#usize me s1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first
      let s2 := alloc.vec.Vec.deref v2
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s2
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second
      let s3 := alloc.vec.Vec.deref v4
      let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s3
      let mask ← alloc.vec.CloneVec.clone core.clone.CloneU32 n.drawn.mask
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) n.salt
      let v6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) n.keys
      let s4 := alloc.vec.Vec.deref v6
      let v7 ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone s4
      audit.Opening.put
        {
          salt := a,
          keys := v7,
          centres := (Array.make 2#usize [ v3, v5 ]),
          mask
        } out
    else
      let b1 ← commit.At.sends «at» 1#usize me
      if b1
      then
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) n.salt
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) n.message
        let s1 := alloc.vec.Vec.deref v
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
      else ok out
  else
    let b ← commit.At.sends «at» 1#usize me
    if b
    then
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) n.salt
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) n.message
      let s1 := alloc.vec.Vec.deref v
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    else ok out

/-- [frazil_robust::ahead::open_at]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.open_at
  (place : Option ahead.Nonce)
  (t : (frazil.profile.Profile × commit.At × Std.Usize)) (audited : Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  match place with
  | none => ok (false, out)
  | some n => let out1 ← ahead.open_one n t audited out
              ok (true, out1)

/-- [frazil_robust::ahead::waiting]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.waiting_loop.body
  (modulus : frazil.draw.Modulus) (shown : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (u : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) u i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) shown
        i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← 1#u64 <<< 17#i32
    let i5 ← frazil.draw.Modulus.scaled modulus i3 i4
    let i6 ← frazil.draw.Modulus.add modulus i1 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) u
        i
    let u1 := index_mut_back i6
    ok (cont (iter1, u1))

/-- [frazil_robust::ahead::waiting]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.waiting_loop
  (iter : core.ops.range.Range Std.Usize) (modulus : frazil.draw.Modulus)
  (shown : alloc.vec.Vec Std.U32) (u : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, u1) => ahead.waiting_loop.body modulus shown iter1 u1)
    (iter, u)

/-- [frazil_robust::ahead::waiting]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.waiting
  (place : Option ahead.Nonce) (modulus : frazil.draw.Modulus)
  (shown : alloc.vec.Vec Std.U32) :
  Result (Option stock.Ready)
  := do
  match place with
  | none => ok none
  | some n =>
    let lanes ← alloc.vec.CloneVec.clone core.clone.CloneU32 n.drawn.lanes
    let u ← alloc.vec.CloneVec.clone core.clone.CloneU64 n.drawn.u
    let i := alloc.vec.Vec.len u
    let u1 ←
      ahead.waiting_loop { start := 0#usize, «end» := i } modulus shown u
    let a := Array.repeat 64#usize 0#u8
    ok (some
      {
        data := { lanes, u := u1, shown },
        w := (alloc.vec.Vec.new Std.U16),
        d := a,
        mark := stock.Mark.Sent
      })

/-- [frazil_robust::ahead::take_one]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.take_one_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values i
    let i2 ← lift (UScalar.cast .U16 i1)
    let v1 ← alloc.vec.Vec.push v i2
    ok (cont (iter1, v1))

/-- [frazil_robust::ahead::take_one]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.take_one_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, v1) => ahead.take_one_loop.body values iter1 v1)
    (iter, v)

/-- [frazil_robust::ahead::take_one]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.take_one
  (place : Option stock.Ready) («name» : frazil.view.Name)
  (bytes : Slice Std.U8) :
  Result (Bool × (Option stock.Ready))
  := do
  match place with
  | none => ok (true, none)
  | some ready =>
    let b ←
      core.cmp.PartialEq.ne.trait_default stock.Mark.Insts.CoreCmpPartialEqMark
        ready.mark stock.Mark.Sent
    if b
    then ok (true, place)
    else
      let i ← Array.index_usize frazil.profile.PLACES 1#usize
      let r ← seed_engine.wire.take_values bytes i 14#usize
      match r with
      | core.result.Result.Ok values =>
        let i1 := alloc.vec.Vec.len values
        let v ←
          ahead.take_one_loop { start := 0#usize, «end» := i1 } ready.w values
        let a ← frazil.view.attempt «name» bytes
        ok (true, some { ready with w := v, d := a, mark := stock.Mark.Free })
      | core.result.Result.Err _ => ok (false, place)

/-- [frazil_robust::ahead::sent]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.sent_loop.body
  (sums : Slice audit.Sums) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i =>
    let s ← Slice.index_usize sums i
    let v ← Array.index_usize s.x 0#usize
    let s1 := alloc.vec.Vec.deref v
    ct.open_slice core.marker.CopyU64 s1
    let s2 ← Slice.index_usize sums i
    let v1 ← Array.index_usize s2.x 1#usize
    let s3 := alloc.vec.Vec.deref v1
    ct.open_slice core.marker.CopyU64 s3
    let s4 ← Slice.index_usize sums i
    let s5 ← core.slice.raw.from_ref s4.mu
    ct.open_slice seed_engine.fq.F.Insts.CoreMarkerCopy s5
    let s6 ← Slice.index_usize sums i
    let s7 ← core.slice.raw.from_ref s6.keys
    ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s7
    ok (cont iter1)

/-- [frazil_robust::ahead::sent]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.sent_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice audit.Sums) :
  Result Unit
  := do
  loop
    (fun iter1 => ahead.sent_loop.body sums iter1)
    iter

/-- [frazil_robust::ahead::sent]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.sent (sums : Slice audit.Sums) : Result Unit := do
  let i := Slice.len sums
  ahead.sent_loop { start := 0#usize, «end» := i } sums

/-- [frazil_robust::ahead::opened]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.opened
  (run : seed_engine.run.Run) (layout : batch.Layout) (slots : Std.Usize) :
  Result ((core.result.Result dead.Aid seed_engine.Abort) ×
    seed_engine.run.Run)
  := do
  let p ← seed_engine.run.firm.Run.phase run
  let b ←
    seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p
      seed_engine.run.firm.Phase.Apart
  if b
  then
    let a ← dead.Aid.Insts.CoreDefaultDefault.default
    ok (core.result.Result.Ok a, run)
  else
    let p1 ← seed_engine.run.firm.Run.phase run
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase p1
        seed_engine.run.firm.Phase.Closed
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Order, run)
    else
      let i ← seed_engine.run.Run.impl.done run
      let p2 ← seed_engine.run.Run.impl.plan run
      let i1 ← seed_engine.program.Plan.impl.rounds p2
      if i != i1
      then ok (core.result.Result.Err seed_engine.Abort.Order, run)
      else
        let aid ←
          dead.Aid.new seed_engine.run.Run.Insts.Frazil_robustBatchReplies
            layout slots run
        let (r, run1) ← seed_engine.run.dead.Run.open_batch run
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok aid, run1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dead.Aid (core.convert.FromSame seed_engine.Abort) residual
          ok (r1, run1)

/-- [frazil_robust::ahead::CLAIM]
    Source: 'frazil-robust/src/ahead.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.ahead.CLAIM : Std.U8 := 8#u8

/-- [frazil_robust::ahead::whole]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.whole
  (h : holder.Holder) (request : Slice Std.U8) : Result Bool := do
  let b ← core.slice.Slice.is_empty request
  if b
  then ok true
  else
    let i ← Slice.index_usize request 0#usize
    if i != ahead.CLAIM
    then ok true
    else frazil.key.Share.fits h.share h.keys

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::of]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.of
  (source : items.Source) (stage : ahead.Stage) : Result ahead.Ahead := do
  let kits ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      draw.OfKit.Insts.ZeroizeZeroize) (alloc.vec.Vec.new draw.OfKit)
  let digest := Array.repeat 64#usize 0#u8
  let last := Array.repeat 64#usize 0#u8
  ok
    {
      source,
      stage,
      digest,
      last,
      nonces := (alloc.vec.Vec.new (Option ahead.Nonce)),
      kits,
      audited := (alloc.vec.Vec.new Std.Usize),
      late := none,
      single := false,
      proved := false
    }

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::join]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.join
  (h : holder.Holder) (salt : seed_engine.name.Salt) (request : Slice Std.U8) :
  Result ((core.result.Result (ahead.Ahead × (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × holder.Holder)
  := do
  let r ← seed_engine.name.Request.decode request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← seed_engine.name.Request.admits val h.keys salt
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      if val.outsiders != 0#u32
      then ok (core.result.Result.Err seed_engine.Abort.Order, h)
      else
        let g ← holder.Holder.group h
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let b ← seed_engine.firm.tally.Birth.of val s
        let r2 ← items.Source.new g b
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let g1 ← holder.Holder.group h
          let r3 ← batch.Layout.new g1.profile h.keys.terms val1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (layout, plan) := val2
            if h.crew.preparers != val.preparers
            then
              let g2 ← frazil.key.Share.impl.group h.share
              let r4 ←
                seed_engine.firm.crew.Crew.new h.keys g2.kid val.preparers
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (a, s1) ←
                  seed_engine.firm.claims.Signer.impl.coins h.signer
                let coins ←
                  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    a
                let s2 ←
                  core.array.Array.index (core.ops.index.IndexSlice
                    (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                    (Std.Array.empty Std.U8) ()
                let a1 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (Array.Insts.ZeroizeZeroize 64#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    coins
                let r5 ←
                  seed_engine.run.firm.Run.start_firm h.keys val3 salt (val,
                    s2) plan a1
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let (run, out) := val4
                  let a2 ← ahead.Ahead.of val1 (ahead.Stage.Batch run layout)
                  ok (core.result.Result.Ok (a2, out),
                    { h with signer := s1, crew := val3 })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (ahead.Ahead × (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame seed_engine.Abort) residual
                  ok (r6, { h with signer := s1, crew := val3 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (ahead.Ahead × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame seed_engine.Abort) residual
                ok (r5, h)
            else
              let (a, s1) ← seed_engine.firm.claims.Signer.impl.coins h.signer
              let coins ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
              let s2 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                  (Std.Array.empty Std.U8) ()
              let a1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) coins
              let r4 ←
                seed_engine.run.firm.Run.start_firm h.keys h.crew salt (val,
                  s2) plan a1
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (run, out) := val3
                let a2 ← ahead.Ahead.of val1 (ahead.Stage.Batch run layout)
                ok (core.result.Result.Ok (a2, out), { h with signer := s1 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (ahead.Ahead × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame seed_engine.Abort) residual
                ok (r5, { h with signer := s1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (ahead.Ahead × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r4, h)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (ahead.Ahead × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
          ok (r3, h)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (ahead.Ahead × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r2, h)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (ahead.Ahead × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, h)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::pass_one]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.pass_one
  (self : ahead.Ahead) (p : (holder.Holder × frazil.draw.Modulus))
  (held : stock.Held) (p1 : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × ahead.Ahead × stock.Held × (alloc.vec.Vec Std.U8))
  := do
  let (h, modulus) := p
  let (a, shown) := p1
  let g ← holder.Holder.group h
  let «at» ← commit.At.new g.profile self.source a
  let s := alloc.vec.Vec.deref self.audited
  let audited ← audit.has s a
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      ahead.Nonce)) self.nonces a
  let i ← holder.Holder.me h
  let (b, out1) ← ahead.open_at o (g.profile, «at», i) audited out
  if b
  then
    let (held1, out2) ←
      if audited
      then
        do
        let b1 ← holder.Holder.holds h rule.AUDITED
        let h1 ←
          if b1
          then ok held
          else
            do
            let o1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (Option ahead.Nonce)) self.nonces a
            let o2 ← ahead.waiting o1 modulus shown
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option stock.Ready)) held.attempts a
            let v := index_mut_back o2
            ok { held with attempts := v }
        ok (h1, out1)
      else
        do
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
            ahead.Nonce)) self.nonces a
        let o2 ← ahead.waiting o1 modulus shown
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option stock.Ready)) held.attempts a
        let v := index_mut_back o2
        ok ({ held with attempts := v }, out1)
    if audited
    then ok (true, self, held1, out2)
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          ahead.Nonce)) self.nonces a
      let v := index_mut_back none
      ok (true, { self with nonces := v }, held1, out2)
  else ok (false, self, held, out1)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::room]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.room_loop.body
  (s : items.Source) (h : holder.Holder) (p : frazil.profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len)
  | some a =>
    let a1 ← commit.At.new p s a
    let i ← holder.Holder.me h
    let i1 ← audit.Opening.bytes p a1 i
    let len1 ← len + i1
    ok (cont (iter1, len1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::room]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.room_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (h : holder.Holder) (p : frazil.profile.Profile) (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => ahead.Ahead.room_loop.body s h p iter1 len1)
    (iter, len)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::room]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.room
  (self : ahead.Ahead) (h : holder.Holder) : Result Std.Usize := do
  let g ← holder.Holder.group h
  let i := alloc.vec.Vec.len self.nonces
  ahead.Ahead.room_loop { start := 0#usize, «end» := i } self.source h
    g.profile 0#usize

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::pass]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.pass_loop.body
  (h : holder.Holder) (b : Std.Usize) (modulus : frazil.draw.Modulus)
  (iter : core.ops.range.Range Std.Usize) (self : ahead.Ahead)
  (stock1 : stock.Stock) (shown : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.Ahead ×
    stock.Stock × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    Std.U8) × Bool) (ahead.Ahead × stock.Stock × (alloc.vec.Vec Std.U8) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, stock1, out, good))
  | some a =>
    if good
    then
      let (v, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) shown a
      let (v1, v2) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) v
      let (h1, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          stock.Held) stock1 b
      let (good1, self1, h2, out1) ←
        ahead.Ahead.pass_one self (h, modulus) h1 (a, v1) out
      let v3 := index_mut_back1 h2
      let shown1 := index_mut_back v2
      ok (cont (iter1, self1, v3, shown1, out1, good1))
    else ok (cont (iter1, self, stock1, shown, out, false))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::pass]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.pass_loop
  (iter : core.ops.range.Range Std.Usize) (self : ahead.Ahead)
  (h : holder.Holder) (stock1 : stock.Stock)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (b : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (modulus : frazil.draw.Modulus) (good : Bool) :
  Result (ahead.Ahead × stock.Stock × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, self1, stock2, shown1, out1, good1) =>
      ahead.Ahead.pass_loop.body h b modulus iter1 self1 stock2 shown1 out1
      good1)
    (iter, self, stock1, shown, out, good)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::pass]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.pass
  (self : ahead.Ahead) (h : holder.Holder) (stock1 : stock.Stock)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × stock.Stock)
  := do
  let s ← lift (Array.to_slice self.digest)
  let o ← stock.Stock.batch stock1 s
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, stock1)
  | some b =>
    let i ← ahead.Ahead.room self h
    let out := alloc.vec.Vec.with_capacity Std.U8 i
    let i1 ← seed_engine.large.P
    let modulus ← frazil.draw.Modulus.new i1
    let i2 := alloc.vec.Vec.len self.nonces
    let (self1, stock2, out1, good) ←
      ahead.Ahead.pass_loop { start := 0#usize, «end» := i2 } self h stock1
        shown b out modulus true
    if good
    then
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          stock.Held) stock2 b
      let s1 := alloc.vec.Vec.deref out1
      ct.open_slice core.marker.CopyU8 s1
      let v := index_mut_back { h1 with waits := false }
      ok (core.result.Result.Ok out1,
        { self1 with stage := ahead.Stage.Passed }, v)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) out1
      ok (core.result.Result.Err seed_engine.Abort.Order, self1, stock2)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::mark]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.mark
  (self : ahead.Ahead) (h : holder.Holder) (bound : Slice Std.U8)
  (loose : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × ahead.Ahead)
  := do
  let i ← rule.AUDIT_VIEW
  let b ← holder.Holder.holds h i
  if b
  then
    let i1 := alloc.vec.Vec.len self.nonces
    let r ← audit.take_set i1 bound
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (), { self with audited := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)
  else
    let i1 := alloc.vec.Vec.len self.nonces
    let r ← audit.take_set i1 loose
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (), { self with audited := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::in_run]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.in_run
  (self : ahead.Ahead) (h : holder.Holder) (stock1 : stock.Stock)
  (p : (seed_engine.run.Run × batch.Opening)) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × stock.Stock)
  := do
  let (run, opening) := p
  let phase ← seed_engine.run.firm.Run.phase run
  let count := alloc.vec.Vec.len self.nonces
  let i ← seed_engine.run.Run.impl.done run
  let bound : Bool ←
    if i > 0#usize
    then ok true
    else do
         let i1 ← rule.AUDIT_VIEW
         holder.Holder.holds h i1
  let i1 := Slice.len reply
  let i2 ← if bound
           then ok 0#usize
           else audit.set_bytes count
  let cut ← lift (core.num.Usize.saturating_sub i1 i2)
  let v ← ahead.blanked reply cut
  let s := alloc.vec.Vec.deref v
  let (taken, run1) ← seed_engine.run.Run.take run h.keys s
  let b ← ahead.tested taken
  if b
  then
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase phase
        seed_engine.run.firm.Phase.Working
    if b1
    then
      let cf ← core.result.Result.Insts.CoreOpsTry.branch taken
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 ← seed_engine.run.Run.impl.done run1
        if i3 = 1#usize
        then
          let b2 ←
            seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
              seed_engine.run.firm.Phase.Working
          if b2
          then
            let s1 ← seed_engine.run.firm.Run.appended run1
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                { start := cut }
            let (r, self1) ← ahead.Ahead.mark self h s1 s2
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let b3 ← seed_engine.run.firm.Run.has_passed run1 opening.check
              if b3
              then
                let shown ← ahead.all_shown opening self1.source run1 count
                let s3 ← seed_engine.run.firm.Run.views run1
                let i4 ← seed_engine.run.Run.impl.done run1
                let a ← Slice.index_usize s3 i4
                ahead.Ahead.pass { self1 with last := a } h stock1 shown
              else
                let (r1, run2) ← seed_engine.run.Run.send run1 h.keys
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  ok (core.result.Result.Ok val,
                    { self1 with stage := (ahead.Stage.Run run2 opening) },
                    stock1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r2 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r2, self1, stock1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self1, stock1)
          else
            let b3 ← seed_engine.run.firm.Run.has_passed run1 opening.check
            if b3
            then
              let shown ← ahead.all_shown opening self.source run1 count
              let s1 ← seed_engine.run.firm.Run.views run1
              let i4 ← seed_engine.run.Run.impl.done run1
              let a ← Slice.index_usize s1 i4
              ahead.Ahead.pass { self with last := a } h stock1 shown
            else
              let (r, run2) ← seed_engine.run.Run.send run1 h.keys
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                ok (core.result.Result.Ok val,
                  { self with stage := (ahead.Stage.Run run2 opening) },
                  stock1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self, stock1)
        else
          let b2 ← seed_engine.run.firm.Run.has_passed run1 opening.check
          if b2
          then
            let shown ← ahead.all_shown opening self.source run1 count
            let s1 ← seed_engine.run.firm.Run.views run1
            let i4 ← seed_engine.run.Run.impl.done run1
            let a ← Slice.index_usize s1 i4
            ahead.Ahead.pass { self with last := a } h stock1 shown
          else
            let (r, run2) ← seed_engine.run.Run.send run1 h.keys
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              ok (core.result.Result.Ok val,
                { self with stage := (ahead.Stage.Run run2 opening) }, stock1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self, stock1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r, self, stock1)
    else
      let p1 ← seed_engine.run.firm.Run.phase run1
      let b2 ←
        core.cmp.PartialEq.ne.trait_default
          seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase p1
          seed_engine.run.firm.Phase.Closed
      if b2
      then
        let cf ← core.result.Result.Insts.CoreOpsTry.branch taken
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i3 ← seed_engine.run.Run.impl.done run1
          if i3 = 1#usize
          then
            let b3 ←
              seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
                seed_engine.run.firm.Phase.Working
            if b3
            then
              let s1 ← seed_engine.run.firm.Run.appended run1
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                  { start := cut }
              let (r, self1) ← ahead.Ahead.mark self h s1 s2
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let b4 ← seed_engine.run.firm.Run.has_passed run1 opening.check
                if b4
                then
                  let shown ← ahead.all_shown opening self1.source run1 count
                  let s3 ← seed_engine.run.firm.Run.views run1
                  let i4 ← seed_engine.run.Run.impl.done run1
                  let a ← Slice.index_usize s3 i4
                  ahead.Ahead.pass { self1 with last := a } h stock1 shown
                else
                  let (r1, run2) ← seed_engine.run.Run.send run1 h.keys
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    ok (core.result.Result.Ok val,
                      { self1 with stage := (ahead.Stage.Run run2 opening) },
                      stock1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r2 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        seed_engine.Abort) residual
                    ok (r2, self1, stock1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self1, stock1)
            else
              let b4 ← seed_engine.run.firm.Run.has_passed run1 opening.check
              if b4
              then
                let shown ← ahead.all_shown opening self.source run1 count
                let s1 ← seed_engine.run.firm.Run.views run1
                let i4 ← seed_engine.run.Run.impl.done run1
                let a ← Slice.index_usize s1 i4
                ahead.Ahead.pass { self with last := a } h stock1 shown
              else
                let (r, run2) ← seed_engine.run.Run.send run1 h.keys
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  ok (core.result.Result.Ok val,
                    { self with stage := (ahead.Stage.Run run2 opening) },
                    stock1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r1 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r1, self, stock1)
          else
            let b3 ← seed_engine.run.firm.Run.has_passed run1 opening.check
            if b3
            then
              let shown ← ahead.all_shown opening self.source run1 count
              let s1 ← seed_engine.run.firm.Run.views run1
              let i4 ← seed_engine.run.Run.impl.done run1
              let a ← Slice.index_usize s1 i4
              ahead.Ahead.pass { self with last := a } h stock1 shown
            else
              let (r, run2) ← seed_engine.run.Run.send run1 h.keys
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                ok (core.result.Result.Ok val,
                  { self with stage := (ahead.Stage.Run run2 opening) },
                  stock1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self, stock1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r, self, stock1)
      else
        ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
          { self with stage := (ahead.Stage.Run run1 opening) }, stock1)
  else
    let cf ← core.result.Result.Insts.CoreOpsTry.branch taken
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 ← seed_engine.run.Run.impl.done run1
      if i3 = 1#usize
      then
        let b1 ←
          seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
            seed_engine.run.firm.Phase.Working
        if b1
        then
          let s1 ← seed_engine.run.firm.Run.appended run1
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
              { start := cut }
          let (r, self1) ← ahead.Ahead.mark self h s1 s2
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let b2 ← seed_engine.run.firm.Run.has_passed run1 opening.check
            if b2
            then
              let shown ← ahead.all_shown opening self1.source run1 count
              let s3 ← seed_engine.run.firm.Run.views run1
              let i4 ← seed_engine.run.Run.impl.done run1
              let a ← Slice.index_usize s3 i4
              ahead.Ahead.pass { self1 with last := a } h stock1 shown
            else
              let (r1, run2) ← seed_engine.run.Run.send run1 h.keys
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                ok (core.result.Result.Ok val,
                  { self1 with stage := (ahead.Stage.Run run2 opening) },
                  stock1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r2, self1, stock1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self1, stock1)
        else
          let b2 ← seed_engine.run.firm.Run.has_passed run1 opening.check
          if b2
          then
            let shown ← ahead.all_shown opening self.source run1 count
            let s1 ← seed_engine.run.firm.Run.views run1
            let i4 ← seed_engine.run.Run.impl.done run1
            let a ← Slice.index_usize s1 i4
            ahead.Ahead.pass { self with last := a } h stock1 shown
          else
            let (r, run2) ← seed_engine.run.Run.send run1 h.keys
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              ok (core.result.Result.Ok val,
                { self with stage := (ahead.Stage.Run run2 opening) }, stock1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self, stock1)
      else
        let b1 ← seed_engine.run.firm.Run.has_passed run1 opening.check
        if b1
        then
          let shown ← ahead.all_shown opening self.source run1 count
          let s1 ← seed_engine.run.firm.Run.views run1
          let i4 ← seed_engine.run.Run.impl.done run1
          let a ← Slice.index_usize s1 i4
          ahead.Ahead.pass { self with last := a } h stock1 shown
        else
          let (r, run2) ← seed_engine.run.Run.send run1 h.keys
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok val,
              { self with stage := (ahead.Stage.Run run2 opening) }, stock1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self, stock1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r, self, stock1)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::root]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.root_loop.body
  (s : items.Source) (coins : zeroize.Zeroizing (Array Std.U8 64#usize))
  (group : frazil.key.Group) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option ahead.Nonce))
  (leaves : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option ahead.Nonce)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    64#usize)))) ((alloc.vec.Vec (Option ahead.Nonce)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 64#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, leaves))
  | some a =>
    let «at» ← commit.At.new group.profile s a
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        ahead.Nonce)) v a
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) coins
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        leaves
    let (o2, v2) ← ahead.commit_to o1 (group, «at», me) a1 v1
    let leaves1 := deref_mut_back v2
    let v3 := index_mut_back o2
    ok (cont (iter1, v3, leaves1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::root]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.root_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (v : alloc.vec.Vec (Option ahead.Nonce))
  (coins : zeroize.Zeroizing (Array Std.U8 64#usize))
  (leaves : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (group : frazil.key.Group) (me : Std.Usize) :
  Result ((alloc.vec.Vec (Option ahead.Nonce)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  loop
    (fun (iter1, v1, leaves1) => ahead.Ahead.root_loop.body s coins group me
      iter1 v1 leaves1)
    (iter, v, leaves)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::root]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.root
  (self : ahead.Ahead) (h : holder.Holder) :
  Result ((Array Std.U8 64#usize) × ahead.Ahead × holder.Holder)
  := do
  let (a, s) ← seed_engine.firm.claims.Signer.impl.coins h.signer
  let coins ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i := alloc.vec.Vec.len self.nonces
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let leaves ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let group ← holder.Holder.group { h with signer := s }
  let me ← holder.Holder.me { h with signer := s }
  let i1 := alloc.vec.Vec.len self.nonces
  let (v1, leaves1) ←
    ahead.Ahead.root_loop { start := 0#usize, «end» := i1 } self.source
      self.nonces coins leaves group me
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) leaves1
  let s1 := alloc.vec.Vec.deref v2
  let a1 ← commit.root self.source.rid me s1
  let a2 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
  ok (a2, { self with nonces := v1 }, { h with signer := s })

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::cover_slot]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.cover_slot
  (self : ahead.Ahead) (m : Std.Usize) (run : seed_engine.run.Run)
  (l : frazil.batch.Kits) (s : Std.Usize) :
  Result seed_engine.run.Run
  := do
  let p ← seed_engine.run.firm.Run.phase run
  let b ←
    seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p
      seed_engine.run.firm.Phase.Working
  if b
  then
    let i ← seed_engine.run.Run.impl.done run
    let p1 ← seed_engine.run.Run.impl.plan run
    let i1 ← seed_engine.program.Plan.ready p1 l.covered
    if i = i1
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize)
          self.kits
      let s1 := alloc.vec.Vec.deref v
      let p2 ← seed_engine.run.Run.impl.plan run
      let i2 ← seed_engine.program.Plan.count p2 l.covered
      let sum ← ahead.unmasked s1 (self.source.slots, s) m i2
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) sum
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s3 ← ahead.add_lifts run l s2
      let v2 := deref_mut_back1 s3
      let sum1 := deref_mut_back v2
      let (v3, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) sum1
      let (v4, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v3
      seed_engine.run.Run.give_wide run l.covered v4
    else ok run
  else ok run

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::cover]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.cover_loop.body
  (self : ahead.Ahead) (v : alloc.vec.Vec frazil.batch.Kits) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some s =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) v s
    let run1 ← ahead.Ahead.cover_slot self m run k s
    ok (cont (iter1, run1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::cover]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.cover_loop
  (iter : core.ops.range.Range Std.Usize) (self : ahead.Ahead)
  (run : seed_engine.run.Run) (v : alloc.vec.Vec frazil.batch.Kits)
  (m : Std.Usize) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => ahead.Ahead.cover_loop.body self v m iter1 run1)
    (iter, run)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::cover]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.cover
  (self : ahead.Ahead) (h : holder.Holder) (run : seed_engine.run.Run)
  (layout : batch.Layout) :
  Result seed_engine.run.Run
  := do
  let s ← seed_engine.keys.Terms.small h.keys.terms
  let i := alloc.vec.Vec.len layout.kits
  ahead.Ahead.cover_loop { start := 0#usize, «end» := i } self run layout.kits
    s.m

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::draw]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.draw
  (self : ahead.Ahead) (h : holder.Holder) : Result ahead.Ahead := do
  let g ← holder.Holder.group h
  let attempts ← items.upto self.source.order.attempts
  let kits ← items.upto self.source.order.kits
  let s := alloc.vec.Vec.deref attempts
  let s1 := alloc.vec.Vec.deref kits
  let (drawn, kits1) ←
    draw.items h.keys g.profile (self.source.rid, self.source.slots) s s1
  let i ← holder.Holder.me h
  let v ← ahead.own_keys g.profile self.source i
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Std.Array.empty frazil.sources.Want))
  let keys ← frazil.sources.expand h.keys self.source.rid s2 s3
  let i1 ← holder.Holder.me h
  let (s4, _) ← lift (alloc.vec.Vec.deref_mut drawn)
  let s5 := alloc.vec.Vec.deref keys.own_k
  let (v1, _) ← ahead.nonces g.profile self.source i1 s4 s5
  ok { self with nonces := v1, kits := kits1 }

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::form_one]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.form_one
  (self : ahead.Ahead) (m : Std.Usize)
  (p : (seed_engine.run.Run × batch.Layout)) (a : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × ahead.Ahead)
  := do
  let (run, layout) := p
  let v ← batch.Layout.reads layout self.source a
  let s := alloc.vec.Vec.deref v
  let rho ← ahead.read run s m
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      ahead.Nonce)) self.nonces a
  let s1 := alloc.vec.Vec.deref rho
  let (out, o1) ← ahead.describe o (layout, self.source, run) (a, m) s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) rho
  let v1 := index_mut_back o1
  ok (out, { self with nonces := v1 })

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::form]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.form_loop.body
  (m : Std.Usize) (run : seed_engine.run.Run) (layout : batch.Layout)
  (iter : core.ops.range.Range Std.Usize) (self : ahead.Ahead)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.Ahead ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × ahead.Ahead))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some a =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (result1, self1) ← ahead.Ahead.form_one self m (run, layout) a
      ok (cont (iter1, self1, result1))
    else ok (cont (iter1, self, result))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::form]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.form_loop
  (iter : core.ops.range.Range Std.Usize) (self : ahead.Ahead) (m : Std.Usize)
  (run : seed_engine.run.Run) (layout : batch.Layout)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × ahead.Ahead)
  := do
  loop
    (fun (iter1, self1, result1) => ahead.Ahead.form_loop.body m run layout
      iter1 self1 result1)
    (iter, self, result)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::form]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.form
  (self : ahead.Ahead) (m : Std.Usize) (run : seed_engine.run.Run)
  (layout : batch.Layout) :
  Result ((core.result.Result Unit seed_engine.Abort) × ahead.Ahead)
  := do
  let i := alloc.vec.Vec.len self.nonces
  ahead.Ahead.form_loop { start := 0#usize, «end» := i } self m run layout
    (core.result.Result.Ok ())

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::give]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.give_loop.body
  (self : ahead.Ahead) (slot : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U64)
  (minus : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, minus))
  | some k =>
    let i ← k % count
    let i1 ← self.source.slots * i
    let i2 ← i1 + slot
    let place ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        ahead.Nonce)) self.nonces i2
    let i3 ← k / count
    let i4 ← frazil.profile.BOTH * k
    let i5 ← k + 1#usize
    let i6 ← frazil.profile.BOTH * i5
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i4, «end» := i6 }
    let i7 ← 256#usize * k
    let i8 ← k + 1#usize
    let i9 ← 256#usize * i8
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) minus { start := i7, «end» := i9 }
    let (s2, s3) ← ahead.lay place i3 s s1
    let minus1 := index_mut_back1 s3
    let x1 := index_mut_back s2
    ok (cont (iter1, x1, minus1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::give]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.give_loop
  (iter : core.ops.range.Range Std.Usize) (self : ahead.Ahead)
  (slot : Std.Usize) (count : Std.Usize) (x : alloc.vec.Vec Std.U64)
  (minus : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, x1, minus1) => ahead.Ahead.give_loop.body self slot count
      iter1 x1 minus1)
    (iter, x, minus)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::give]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.give
  (self : ahead.Ahead) (h : holder.Holder) (run : seed_engine.run.Run)
  (row : batch.Row) (slot : Std.Usize) :
  Result seed_engine.run.Run
  := do
  let s ← seed_engine.keys.Terms.small h.keys.terms
  let p ← seed_engine.run.Run.impl.plan run
  let i ← seed_engine.program.Plan.count p row.minus
  let count ← i / 256#usize
  let i1 ← s.m * frazil.profile.BOTH
  let i2 ← i1 * count
  let x ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 ← s.m * 256#usize
  let i4 ← i3 * count
  let minus ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i4
  let i5 ← s.m * count
  let (x1, minus1) ←
    ahead.Ahead.give_loop { start := 0#usize, «end» := i5 } self slot count x
      minus
  let run1 ← seed_engine.run.Run.give_wide run row.x x1
  let run2 ← seed_engine.run.Run.give_wide run1 row.minus minus1
  let (_, s1, _) ← frazil.key.Share.points h.share
  let v ← Slice.index_usize s1 slot
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
  seed_engine.run.Run.give_wide run2 row.key v1

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::end]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.end
  (self : ahead.Ahead) (stock1 : stock.Stock) :
  Result (ahead.Ahead × stock.Stock)
  := do
  let s ← lift (Array.to_slice self.digest)
  let o ← stock.Stock.batch stock1 s
  let stock2 ←
    match o with
    | none => ok stock1
    | some b =>
      do
      let (h, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          stock.Held) stock1 b
      let v := index_mut_back { h with waits := false }
      ok v
  let z ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize)
      self.kits
  let stock3 ← stock.Stock.sweep stock2
  ok
    ({
       self
         with
         stage := ahead.Stage.Over,
         nonces := (alloc.vec.Vec.new (Option ahead.Nonce)),
         kits := z
     }, stock3)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::open]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.open_loop.body
  (b : seed_engine.firm.tally.Birth) (o : items.Order)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (s : ahead.Stage)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Option ahead.Nonce))
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (v1 : alloc.vec.Vec Std.Usize) (o1 : Option (Array Std.U8 32#usize))
  (b1 : Bool) (b2 : Bool) (s1 : frazil.key.Share) (t : seed_engine.keys.Terms)
  (i1 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : seed_engine.keys.Tag)
  (o2 : seed_engine.keys.Origin) (a4 : Array Std.U8 64#usize)
  (o3 : Option seed_engine.sealed.Hedge) (s2 : seed_engine.firm.claims.Signer)
  (r : seed_engine.firm.claims.Roster) (c : seed_engine.firm.crew.Crew)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable) (p : (Std.U64 × Std.U64))
  (v7 : alloc.vec.Vec batch.Row) (iter : core.ops.range.Range Std.Usize)
  (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done run)
  | some slot =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Row) v7
        slot
    let run1 ←
      ahead.Ahead.give
        {
          source := { birth := b, order := o, rid := a, slots := i },
          stage := s,
          digest := a1,
          last := a2,
          nonces := v,
          kits := z,
          audited := v1,
          late := o1,
          single := b1,
          proved := b2
        }
        {
          share := s1,
          keys :=
            {
              terms := t,
              me := i1,
              «name» := a3,
              pairs := v2,
              sets := v3,
              seeds := v4,
              crews := v5,
              covers := v6,
              tag := t1,
              origin := o2,
              salt := a4,
              «seal» := o3
            },
          signer := s2,
          roster := r,
          crew := c,
          layer := z1,
          table := ot,
          without := p
        } run r1 slot
    ok (cont (iter1, run1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::open]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.open_loop
  (iter : core.ops.range.Range Std.Usize) (b : seed_engine.firm.tally.Birth)
  (o : items.Order) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (s : ahead.Stage) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Option ahead.Nonce))
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (v1 : alloc.vec.Vec Std.Usize) (o1 : Option (Array Std.U8 32#usize))
  (b1 : Bool) (b2 : Bool) (s1 : frazil.key.Share) (t : seed_engine.keys.Terms)
  (i1 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : seed_engine.keys.Tag)
  (o2 : seed_engine.keys.Origin) (a4 : Array Std.U8 64#usize)
  (o3 : Option seed_engine.sealed.Hedge) (s2 : seed_engine.firm.claims.Signer)
  (r : seed_engine.firm.claims.Roster) (c : seed_engine.firm.crew.Crew)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable) (p : (Std.U64 × Std.U64))
  (v7 : alloc.vec.Vec batch.Row) (run : seed_engine.run.Run) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => ahead.Ahead.open_loop.body b o a i s a1 a2 v z v1 o1
      b1 b2 s1 t i1 a3 v2 v3 v4 v5 v6 t1 o2 a4 o3 s2 r c z1 ot p v7 iter1 run1)
    (iter, run)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::open]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.open
  (self : ahead.Ahead) (h : holder.Holder) (stock1 : stock.Stock) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × holder.Holder × stock.Stock)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.nonces
  if b
  then
    let (self1, stock2) ← ahead.Ahead.end self stock1
    ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1, h, stock2)
  else
    let r ← batch.Opening.new h.keys.terms self.source
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (opening, plan) := val
      let g ← holder.Holder.group h
      let «name» ← batch.name g self.source self.digest
      let (a, s) ← seed_engine.firm.claims.Signer.impl.coins h.signer
      let coins ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ self.source.rid ]))
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins
      let r1 ← seed_engine.run.firm.Run.open_firm h.keys «name» s1 plan a1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i := alloc.vec.Vec.len opening.rows
        let run ←
          ahead.Ahead.open_loop { start := 0#usize, «end» := i }
            self.source.birth self.source.order self.source.rid
            self.source.slots self.stage self.digest self.last self.nonces
            self.kits self.audited self.late self.single self.proved 
            h.share h.keys.terms h.keys.me h.keys.name h.keys.pairs h.keys.sets
            h.keys.seeds h.keys.crews h.keys.covers h.keys.tag h.keys.origin
            h.keys.salt h.keys.seal s h.roster h.crew h.layer h.table 
            h.without opening.rows val1
        let (r2, run1) ← seed_engine.run.Run.send run h.keys
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok val2,
            { self with stage := (ahead.Stage.Run run1 opening) },
            { h with signer := s }, stock1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r3, self, { h with signer := s }, stock1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self, { h with signer := s }, stock1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self, h, stock1)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::stock]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.stock_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (modulus : frazil.draw.Modulus) (iter : core.ops.range.Range Std.Usize)
  (made : alloc.vec.Vec items.Kit)
  (kits : alloc.vec.Vec (Option (items.Kit × stock.Mark))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Kit) × (alloc.vec.Vec (Option (items.Kit × stock.Mark))))
    (alloc.vec.Vec (Option (items.Kit × stock.Mark))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kits)
  | some y =>
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice items.Kit)
        made y
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize) z
    let ok1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.OfKit) v
        y
    let (p, k1) ← ahead.masked modulus k ok1.mask
    let kits1 ← alloc.vec.Vec.push kits (some p)
    let made1 := index_mut_back k1
    ok (cont (iter1, made1, kits1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::stock]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.stock_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (made : alloc.vec.Vec items.Kit) (modulus : frazil.draw.Modulus)
  (kits : alloc.vec.Vec (Option (items.Kit × stock.Mark))) :
  Result (alloc.vec.Vec (Option (items.Kit × stock.Mark)))
  := do
  loop
    (fun (iter1, made1, kits1) => ahead.Ahead.stock_loop0.body z modulus iter1
      made1 kits1)
    (iter, made, kits)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::stock]: loop body 1:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.stock_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option stock.Ready)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option stock.Ready))) (alloc.vec.Vec (Option stock.Ready)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempts)
  | some _ =>
    let attempts1 ← alloc.vec.Vec.push attempts none
    ok (cont (iter1, attempts1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::stock]: loop 1:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.stock_loop1
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option stock.Ready)) :
  Result (alloc.vec.Vec (Option stock.Ready))
  := do
  loop
    (fun (iter1, attempts1) => ahead.Ahead.stock_loop1.body iter1 attempts1)
    (iter, attempts)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::stock]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.stock
  (self : ahead.Ahead) (stock1 : stock.Stock) (made : alloc.vec.Vec items.Kit)
  :
  Result (ahead.Ahead × stock.Stock)
  := do
  let i ← seed_engine.large.P
  let modulus ← frazil.draw.Modulus.new i
  let kits :=
    alloc.vec.Vec.with_capacity (Option (items.Kit × stock.Mark))
      self.source.order.kits
  let attempts :=
    alloc.vec.Vec.with_capacity (Option stock.Ready) self.source.order.attempts
  let kits1 ←
    ahead.Ahead.stock_loop0
      { start := 0#usize, «end» := self.source.order.kits } self.kits made
      modulus kits
  let attempts1 ←
    ahead.Ahead.stock_loop1
      { start := 0#usize, «end» := self.source.order.attempts } attempts
  let source ← items.Source.Insts.CoreCloneClone.clone self.source
  let coins ←
    alloc.vec.from_elem core.clone.CloneBool true self.source.order.coins
  let v ←
    alloc.vec.Vec.push stock1
      ({
         digest := self.digest,
         source,
         attempts := attempts1,
         kits := kits1,
         coins,
         waits := true
       } : stock.Held)
  let z ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize)
      self.kits
  ok ({ self with kits := z }, v)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::hold]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.hold_loop.body
  (b : seed_engine.firm.tally.Birth) (i : Std.Usize) (count : Std.Usize)
  (i1 : Std.Usize) (b1 : Bool) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (i2 : Std.Usize) (run : seed_engine.run.Run)
  (layout : batch.Layout) (p : frazil.profile.Profile) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (kits : alloc.vec.Vec items.Kit) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Kit)) (alloc.vec.Vec items.Kit))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kits)
  | some y =>
    let k ←
      ahead.kit p m (layout,
        {
          birth := b,
          order :=
            { attempts := i, kits := count, coins := i1, short := b1, late := a
            },
          rid := a1,
          slots := i2
        }, run) y
    let kits1 ← alloc.vec.Vec.push kits k
    ok (cont (iter1, kits1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::hold]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.hold_loop
  (iter : core.ops.range.Range Std.Usize) (b : seed_engine.firm.tally.Birth)
  (i : Std.Usize) (count : Std.Usize) (i1 : Std.Usize) (b1 : Bool)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize) (i2 : Std.Usize)
  (run : seed_engine.run.Run) (layout : batch.Layout)
  (p : frazil.profile.Profile) (m : Std.Usize) (kits : alloc.vec.Vec items.Kit)
  :
  Result (alloc.vec.Vec items.Kit)
  := do
  loop
    (fun (iter1, kits1) => ahead.Ahead.hold_loop.body b i count i1 b1 a a1 i2
      run layout p m iter1 kits1)
    (iter, kits)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::hold]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.hold
  (self : ahead.Ahead) (h : holder.Holder) (stock1 : stock.Stock)
  (run : seed_engine.run.Run) (layout : batch.Layout) :
  Result (ahead.Ahead × stock.Stock)
  := do
  let g ← holder.Holder.group h
  let s ← seed_engine.keys.Terms.small h.keys.terms
  let kits := alloc.vec.Vec.with_capacity items.Kit self.source.order.kits
  let kits1 ←
    ahead.Ahead.hold_loop { start := 0#usize, «end» := self.source.order.kits }
      self.source.birth self.source.order.attempts self.source.order.kits
      self.source.order.coins self.source.order.short self.source.order.late
      self.source.rid self.source.slots run layout g.profile s.m kits
  ahead.Ahead.stock self stock1 kits1

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::ready]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.ready
  (self : ahead.Ahead) (h : holder.Holder) (stock1 : stock.Stock)
  (p : (seed_engine.run.Run × batch.Layout)) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × holder.Holder × stock.Stock × seed_engine.run.Run)
  := do
  let (run, layout) := p
  let (r, run1) ← seed_engine.run.Run.finish run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) val
        { «end» := 8#usize }
    let o ← stock.Stock.batch stock1 s
    let b := core.option.Option.is_some o
    if b
    then
      let i ← rule.NEW_BATCH
      let b1 ← holder.Holder.holds h i
      if b1
      then
        ok (core.result.Result.Err seed_engine.Abort.Used, self, h, stock1,
          run1)
      else
        let (self1, stock2) ←
          ahead.Ahead.hold { self with digest := val } h stock1 run1 layout
        let (r1, self2, h1, stock3) ← ahead.Ahead.open self1 h stock2
        ok (r1, self2, h1, stock3, run1)
    else
      let (self1, stock2) ←
        ahead.Ahead.hold { self with digest := val } h stock1 run1 layout
      let (r1, self2, h1, stock3) ← ahead.Ahead.open self1 h stock2
      ok (r1, self2, h1, stock3, run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self, h, stock1, run1)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::in_batch]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.in_batch
  (self : ahead.Ahead) (h : holder.Holder) (stock1 : stock.Stock)
  (p : (seed_engine.run.Run × batch.Layout)) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × holder.Holder × stock.Stock)
  := do
  let (run, layout) := p
  let phase ← seed_engine.run.firm.Run.phase run
  let b ←
    seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
      seed_engine.run.firm.Phase.Locked
  if b
  then
    let (r, self1, h1, stock2, _) ← ahead.Ahead.ready self h stock1 p reply
    ok (r, self1, h1, stock2)
  else
    let (taken, run1) ← seed_engine.run.Run.take run h.keys reply
    let b1 ← ahead.tested taken
    let failed : Bool ←
      if b1
      then
        do
        let p1 ← seed_engine.run.firm.Run.phase run1
        match p1 with
        | seed_engine.run.firm.Phase.Joining => ok false
        | seed_engine.run.firm.Phase.Apart => ok true
        | seed_engine.run.firm.Phase.Working => ok false
        | seed_engine.run.firm.Phase.Closed => ok true
        | seed_engine.run.firm.Phase.Locked => ok false
        | seed_engine.run.firm.Phase.Ready => ok false
        | seed_engine.run.firm.Phase.Dead => ok false
        | seed_engine.run.firm.Phase.Stopped => ok false
      else ok false
    if failed
    then
      let b2 ←
        core.cmp.PartialEq.ne.trait_default
          seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase phase
          seed_engine.run.firm.Phase.Joining
      if b2
      then
        let b3 ←
          core.cmp.PartialEq.ne.trait_default
            seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase phase
            seed_engine.run.firm.Phase.Working
        if b3
        then
          let cf ← core.result.Result.Insts.CoreOpsTry.branch taken
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let b4 ←
              seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
                seed_engine.run.firm.Phase.Joining
            let self1 ←
              if b4
              then
                do
                let p1 ← seed_engine.run.firm.Run.phase run1
                let b5 ←
                  seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p1
                    seed_engine.run.firm.Phase.Working
                if b5
                then ahead.Ahead.draw self h
                else ok self
              else ok self
            let run2 ← ahead.Ahead.cover self1 h run1 layout
            let (r, run3) ← seed_engine.run.Run.send run2 h.keys
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let p1 ← seed_engine.run.firm.Run.phase run3
              let b5 ←
                seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p1
                  seed_engine.run.firm.Phase.Locked
              if b5
              then
                let b6 ← alloc.vec.Vec.is_empty Global self1.nonces
                if b6
                then
                  ok (core.result.Result.Ok val,
                    { self1 with stage := (ahead.Stage.Batch run3 layout) }, h,
                    stock1)
                else
                  let s ← seed_engine.keys.Terms.small h.keys.terms
                  let (r1, self2) ← ahead.Ahead.form self1 s.m run3 layout
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let (a, self3, h1) ← ahead.Ahead.root self2 h
                    let s1 ← lift (Array.to_slice a)
                    let val1 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val s1
                    ok (core.result.Result.Ok val1,
                      { self3 with stage := (ahead.Stage.Batch run3 layout) },
                      h1, stock1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r2 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        seed_engine.Abort) residual
                    ok (r2, self2, h, stock1)
              else
                ok (core.result.Result.Ok val,
                  { self1 with stage := (ahead.Stage.Batch run3 layout) }, h,
                  stock1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self1, h, stock1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r, self, h, stock1)
        else
          let p1 ← seed_engine.run.firm.Run.phase run1
          let b4 ←
            seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p1
              seed_engine.run.firm.Phase.Locked
          if b4
          then
            let b5 ← alloc.vec.Vec.is_empty Global self.nonces
            if b5
            then
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                { self with stage := (ahead.Stage.Batch run1 layout) }, h,
                stock1)
            else
              let s ← seed_engine.keys.Terms.small h.keys.terms
              let (r, self1) ← ahead.Ahead.form self s.m run1 layout
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (a, self2, h1) ← ahead.Ahead.root self1 h
                let s1 ← lift (Array.to_slice a)
                let val ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                    (alloc.vec.Vec.new Std.U8) s1
                ok (core.result.Result.Ok val,
                  { self2 with stage := (ahead.Stage.Batch run1 layout) }, h1,
                  stock1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self1, h, stock1)
          else
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
              { self with stage := (ahead.Stage.Batch run1 layout) }, h,
              stock1)
      else
        let p1 ← seed_engine.run.firm.Run.phase run1
        let b3 ←
          seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p1
            seed_engine.run.firm.Phase.Locked
        if b3
        then
          let b4 ← alloc.vec.Vec.is_empty Global self.nonces
          if b4
          then
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
              { self with stage := (ahead.Stage.Batch run1 layout) }, h,
              stock1)
          else
            let s ← seed_engine.keys.Terms.small h.keys.terms
            let (r, self1) ← ahead.Ahead.form self s.m run1 layout
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let (a, self2, h1) ← ahead.Ahead.root self1 h
              let s1 ← lift (Array.to_slice a)
              let val ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                  (alloc.vec.Vec.new Std.U8) s1
              ok (core.result.Result.Ok val,
                { self2 with stage := (ahead.Stage.Batch run1 layout) }, h1,
                stock1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self1, h, stock1)
        else
          ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
            { self with stage := (ahead.Stage.Batch run1 layout) }, h, stock1)
    else
      let cf ← core.result.Result.Insts.CoreOpsTry.branch taken
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b2 ←
          seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
            seed_engine.run.firm.Phase.Joining
        let self1 ←
          if b2
          then
            do
            let p1 ← seed_engine.run.firm.Run.phase run1
            let b3 ←
              seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p1
                seed_engine.run.firm.Phase.Working
            if b3
            then ahead.Ahead.draw self h
            else ok self
          else ok self
        let run2 ← ahead.Ahead.cover self1 h run1 layout
        let (r, run3) ← seed_engine.run.Run.send run2 h.keys
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let p1 ← seed_engine.run.firm.Run.phase run3
          let b3 ←
            seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p1
              seed_engine.run.firm.Phase.Locked
          if b3
          then
            let b4 ← alloc.vec.Vec.is_empty Global self1.nonces
            if b4
            then
              ok (core.result.Result.Ok val,
                { self1 with stage := (ahead.Stage.Batch run3 layout) }, h,
                stock1)
            else
              let s ← seed_engine.keys.Terms.small h.keys.terms
              let (r1, self2) ← ahead.Ahead.form self1 s.m run3 layout
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (a, self3, h1) ← ahead.Ahead.root self2 h
                let s1 ← lift (Array.to_slice a)
                let val1 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val s1
                ok (core.result.Result.Ok val1,
                  { self3 with stage := (ahead.Stage.Batch run3 layout) }, h1,
                  stock1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r2, self2, h, stock1)
          else
            ok (core.result.Result.Ok val,
              { self1 with stage := (ahead.Stage.Batch run3 layout) }, h,
              stock1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r1, self1, h, stock1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r, self, h, stock1)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::step]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.step
  (self : ahead.Ahead) (h : holder.Holder) (stock1 : stock.Stock)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × holder.Holder × stock.Stock)
  := do
  let (stage, s) := core.mem.replace self.stage ahead.Stage.Over
  match stage with
  | ahead.Stage.Batch run layout =>
    let (out, self1, h1, stock2) ←
      ahead.Ahead.in_batch { self with stage := s } h stock1 (run, layout)
        reply
    let b ← core.result.Result.is_err out
    if b
    then
      let (self2, stock3) ← ahead.Ahead.end self1 stock2
      ok (out, self2, h1, stock3)
    else ok (out, self1, h1, stock2)
  | ahead.Stage.Dead _ _ =>
    ok (core.result.Result.Err seed_engine.Abort.Order, { self with stage }, h,
      stock1)
  | ahead.Stage.Run run opening =>
    let (out, self1, stock2) ←
      ahead.Ahead.in_run { self with stage := s } h stock1 (run, opening) reply
    let b ← core.result.Result.is_err out
    if b
    then
      let (self2, stock3) ← ahead.Ahead.end self1 stock2
      ok (out, self2, h, stock3)
    else ok (out, self1, h, stock2)
  | ahead.Stage.Passed =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with stage := ahead.Stage.Passed }, h, stock1)
  | ahead.Stage.Over =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with stage := ahead.Stage.Over }, h, stock1)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::points]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.points_loop.body
  (s : items.Source) (v : alloc.vec.Vec Std.Usize) (h : holder.Holder)
  (iter : core.ops.range.Range Std.Usize)
  (wants : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want)) (alloc.vec.Vec frazil.sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wants)
  | some i =>
    let g ← holder.Holder.group h
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let a ← commit.At.new g.profile s i1
    let v1 ← commit.At.keys a
    let s1 := alloc.vec.Vec.deref v1
    let wants1 ←
      alloc.vec.Vec.extend_from_slice frazil.sources.Want.Insts.CoreCloneClone
        wants s1
    ok (cont (iter1, wants1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::points]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.points_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (v : alloc.vec.Vec Std.Usize) (h : holder.Holder)
  (wants : alloc.vec.Vec frazil.sources.Want) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  loop
    (fun (iter1, wants1) => ahead.Ahead.points_loop.body s v h iter1 wants1)
    (iter, wants)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::points]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.points
  (self : ahead.Ahead) (h : holder.Holder) :
  Result frazil.sources.Expanded
  := do
  let i := alloc.vec.Vec.len self.audited
  let wants ←
    ahead.Ahead.points_loop { start := 0#usize, «end» := i } self.source
      self.audited h (alloc.vec.Vec.new frazil.sources.Want)
  let s := alloc.vec.Vec.deref wants
  let s1 ← lift (Array.to_slice (Std.Array.empty frazil.sources.Want))
  frazil.sources.expand h.keys self.source.rid s s1

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::sums_of]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.sums_of
  (self : ahead.Ahead) (p : frazil.profile.Profile) (attempt : Std.Usize)
  (late : Slice Std.U8) (keys : Slice seed_engine.k.K) :
  Result (Option audit.Sums)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      ahead.Nonce)) self.nonces attempt
  match o with
  | none => ok none
  | some n =>
    let w ← audit.Weights.new p self.last attempt late
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) n.x
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref n.drawn.mask
    let s2 ← audit.Weights.sums w s s1 keys
    ok (some s2)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::summed]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.summed_loop.body
  (s : items.Source) (s1 : ahead.Stage) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Option ahead.Nonce))
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (v1 : alloc.vec.Vec Std.Usize) (o : Option (Array Std.U8 32#usize))
  (b : Bool) (b1 : Bool) (late : Slice Std.U8) (f : frazil.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a2 : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : frazil.profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b2 : Bool) (s2 : frazil.profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b3 : Bool) (g : frazil.sealed.Guards)
  (i9 : Std.U8) (keys : frazil.sources.Expanded) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec audit.Sums)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    audit.Sums) × Bool) ((alloc.vec.Vec audit.Sums) × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (out, good))
  | some i10 =>
    if good
    then
      let i11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v1 i10
      let i12 ← each * i10
      let i13 ← i10 + 1#usize
      let i14 ← each * i13
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          seed_engine.k.K) keys.k { start := i12, «end» := i14 }
      let o2 ←
        ahead.Ahead.sums_of
          {
            source := s,
            stage := s1,
            digest := a,
            last := a1,
            nonces := v,
            kits := z,
            audited := v1,
            late := o,
            single := b,
            proved := b1
          }
          {
            form := f,
            t := i,
            n := i1,
            f := i2,
            slots := i3,
            panels := a2,
            digits := i4,
            row := r,
            last := i5,
            level := i6,
            late := b2,
            seeds := s2,
            cheaters := i7,
            signers := i8,
            firm := b3,
            guards := g,
            levers := i9
          } i11 late s3
      match o2 with
      | none => ok (cont (iter1, out, false))
      | some sums =>
        let out1 ← alloc.vec.Vec.push out sums
        ok (cont (iter1, out1, true))
    else ok (cont (iter1, out, false))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::summed]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.summed_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source) (s1 : ahead.Stage)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Option ahead.Nonce))
  (z : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (v1 : alloc.vec.Vec Std.Usize) (o : Option (Array Std.U8 32#usize))
  (b : Bool) (b1 : Bool) (late : Slice Std.U8) (f : frazil.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a2 : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : frazil.profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b2 : Bool) (s2 : frazil.profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b3 : Bool) (g : frazil.sealed.Guards)
  (i9 : Std.U8) (keys : frazil.sources.Expanded)
  (out : alloc.vec.Vec audit.Sums) (each : Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec audit.Sums) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => ahead.Ahead.summed_loop.body s s1 a a1 v z v1
      o b b1 late f i i1 i2 i3 a2 i4 r i5 i6 b2 s2 i7 i8 b3 g i9 keys each
      iter1 out1 good1)
    (iter, out, good)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::summed]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.summed
  (self : ahead.Ahead) (h : holder.Holder) (late : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec audit.Sums) seed_engine.Abort)
  := do
  let g ← holder.Holder.group h
  let keys ← ahead.Ahead.points self h
  let i := alloc.vec.Vec.len self.audited
  let out := alloc.vec.Vec.with_capacity audit.Sums i
  let i1 ← Array.index_usize g.profile.panels 1#usize
  let i2 ← Array.index_usize g.profile.panels 1#usize
  let i3 ← i2 + 1#usize
  let i4 ← i1 * i3
  let each ← i4 / 2#usize
  let i5 := alloc.vec.Vec.len self.audited
  let (out1, good) ←
    ahead.Ahead.summed_loop { start := 0#usize, «end» := i5 } self.source
      self.stage self.digest self.last self.nonces self.kits self.audited
      self.late self.single self.proved late g.profile.form g.profile.t
      g.profile.n g.profile.f g.profile.slots g.profile.panels g.profile.digits
      g.profile.row g.profile.last g.profile.level g.profile.late
      g.profile.seeds g.profile.cheaters g.profile.signers g.profile.firm
      g.profile.guards g.profile.levers keys out each true
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::sums]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.sums_loop.body
  (sums : alloc.vec.Vec audit.Sums) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice audit.Sums)
        sums i
    let out1 ← audit.Sums.put s out
    ok (cont (iter1, out1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::sums]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.sums_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (sums : alloc.vec.Vec audit.Sums) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.Ahead.sums_loop.body sums iter1 out1)
    (iter, out)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::sums]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.sums
  (self : ahead.Ahead) (h : holder.Holder) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead)
  := do
  let late := Array.repeat 32#usize 0#u8
  let (s, b) ←
    match self.stage with
    | ahead.Stage.Batch _ _ => ok (self.stage, false)
    | ahead.Stage.Dead _ _ => ok (self.stage, false)
    | ahead.Stage.Run _ _ => ok (self.stage, false)
    | ahead.Stage.Passed => ok (ahead.Stage.Passed, true)
    | ahead.Stage.Over => ok (ahead.Stage.Over, false)
  if b
  then
    let b1 := core.option.Option.is_some self.late
    if b1
    then
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with stage := s })
    else
      let b2 ← alloc.vec.Vec.is_empty Global self.audited
      if b2
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with stage := s })
      else
        let i := Slice.len request
        if i != 32#usize
        then
          ok (core.result.Result.Err seed_engine.Abort.Malformed,
            { self with stage := s })
        else
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut late)
          let s2 ←
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 request
          let late1 := to_slice_mut_back s2
          let s3 ← lift (Array.to_slice late1)
          let r ←
            ahead.Ahead.summed { self with stage := s, late := (some late1) } h
              s3
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i1 := alloc.vec.Vec.len val
            let g ← holder.Holder.group h
            let i2 ← audit.Sums.bytes g.profile
            let i3 ← i1 * i2
            let out ←
              alloc.vec.Vec.reserve Global (alloc.vec.Vec.new Std.U8) i3
            let i4 := alloc.vec.Vec.len val
            let out1 ←
              ahead.Ahead.sums_loop { start := 0#usize, «end» := i4 } out val
            let s4 := alloc.vec.Vec.deref out1
            ct.open_slice core.marker.CopyU8 s4
            ok (core.result.Result.Ok out1,
              { self with stage := s, late := (some late1) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, { self with stage := s, late := (some late1) })
  else
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with stage := s })

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::keys]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.keys_loop.body
  (v : alloc.vec.Vec seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::keys]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.keys_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.Ahead.keys_loop.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::keys]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.keys
  (self : ahead.Ahead) (h : holder.Holder) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead)
  := do
  let (s, b) ←
    match self.stage with
    | ahead.Stage.Batch _ _ => ok (self.stage, false)
    | ahead.Stage.Dead _ _ => ok (self.stage, false)
    | ahead.Stage.Run _ _ => ok (self.stage, false)
    | ahead.Stage.Passed => ok (ahead.Stage.Passed, true)
    | ahead.Stage.Over => ok (ahead.Stage.Over, false)
  let now : Bool ←
    if b
    then
      let b1 := core.option.Option.is_some self.late
      if b1
      then ok (¬ self.single)
      else ok false
    else ok false
  if now
  then
    let b1 ← core.slice.Slice.is_empty request
    if b1
    then
      let keys ← ahead.Ahead.points { self with stage := s } h
      let i := alloc.vec.Vec.len keys.k
      let i1 ← 32#usize * i
      let out := alloc.vec.Vec.with_capacity Std.U8 i1
      let i2 := alloc.vec.Vec.len keys.k
      let out1 ←
        ahead.Ahead.keys_loop { start := 0#usize, «end» := i2 } keys.k out
      let s1 := alloc.vec.Vec.deref out1
      ct.open_slice core.marker.CopyU8 s1
      ok (core.result.Result.Ok out1, { self with stage := s, single := true })
    else
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with stage := s })
  else
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with stage := s })

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::take_all]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.take_all_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize)
  (body : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (held : stock.Held) («at» : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stock.Held ×
    Std.Usize × Bool) (Bool × stock.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, held))
  | some a1 =>
    let s := alloc.vec.Vec.deref v
    let b ← audit.has s a1
    if b
    then ok (cont (iter1, held, «at», good))
    else
      let (held1, good1) ←
        if good
        then
          do
          let (o1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option stock.Ready)) held.attempts a1
          let i ← «at» + frazil.view.COMMITMENT
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
              { start := «at», «end» := i }
          let (good2, o2) ← ahead.take_one o1 { batch := a, index := a1 } s1
          let v1 := index_mut_back o2
          ok ({ held with attempts := v1 }, good2)
        else ok (held, false)
      let at1 ← «at» + frazil.view.COMMITMENT
      ok (cont (iter1, held1, at1, good1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::take_all]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.take_all_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.Usize) (held : stock.Held) (body : Slice Std.U8)
  («at» : Std.Usize) (good : Bool) :
  Result (Bool × stock.Held)
  := do
  loop
    (fun (iter1, held1, at1, good1) => ahead.Ahead.take_all_loop.body a v body
      iter1 held1 at1 good1)
    (iter, held, «at», good)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::take_all]:
    Source: 'frazil-robust/src/ahead.rs' -/
@[reducible]
def _root_.frazil_robust.ahead.Ahead.take_all
  (self : ahead.Ahead) (held : stock.Held) (body : Slice Std.U8) :
  Result (Bool × stock.Held)
  := do
  ahead.Ahead.take_all_loop
    { start := 0#usize, «end» := self.source.order.attempts } self.digest
    self.audited held body 0#usize true

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::take]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.take
  (self : ahead.Ahead) (stock1 : stock.Stock) (body : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × ahead.Ahead ×
    stock.Stock)
  := do
  let (s, b) ←
    match self.stage with
    | ahead.Stage.Batch _ _ => ok (self.stage, false)
    | ahead.Stage.Dead _ _ => ok (self.stage, false)
    | ahead.Stage.Run _ _ => ok (self.stage, false)
    | ahead.Stage.Passed => ok (ahead.Stage.Passed, true)
    | ahead.Stage.Over => ok (ahead.Stage.Over, false)
  if b
  then
    let i := Slice.len body
    let i1 := alloc.vec.Vec.len self.audited
    let i2 ← self.source.order.attempts - i1
    let i3 ← frazil.view.COMMITMENT * i2
    if i != i3
    then
      ok (core.result.Result.Err seed_engine.Abort.Malformed,
        { self with stage := s }, stock1)
    else
      let s1 ← lift (Array.to_slice self.digest)
      let o ← stock.Stock.batch stock1 s1
      match o with
      | none =>
        let (self1, stock2) ← ahead.Ahead.end { self with stage := s } stock1
        ok (core.result.Result.Ok (), self1, stock2)
      | some b1 =>
        let (h, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            stock.Held) stock1 b1
        let (b2, h1) ← ahead.Ahead.take_all { self with stage := s } h body
        if b2
        then
          let v := index_mut_back h1
          let (self1, stock2) ← ahead.Ahead.end { self with stage := s } v
          ok (core.result.Result.Ok (), self1, stock2)
        else
          let v := index_mut_back h1
          ok (core.result.Result.Err seed_engine.Abort.Malformed,
            { self with stage := s }, v)
  else
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with stage := s }, stock1)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::on_sums]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.on_sums
  (self : ahead.Ahead) (h : holder.Holder) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  match self.late with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some late =>
    let s ← lift (Array.to_slice late)
    let r ← ahead.Ahead.summed self h s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      ahead.sent s1
      let s2 := alloc.vec.Vec.deref self.audited
      let beside ← ahead.Ahead.described self s2
      let g ← holder.Holder.group h
      let i ← holder.Holder.me h
      let s3 ← lift (Array.to_slice late)
      let s4 := alloc.vec.Vec.deref self.audited
      let s5 := alloc.vec.Vec.deref beside
      let s6 := alloc.vec.Vec.deref val
      let r1 ←
        case.sums (g, h.keys.terms, i) (self.source, self.last, s3) (s4, s5) s6
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (case1, shadow) := val1
        ok (core.result.Result.Ok (case1, shadow, beside))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
          (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
        (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
        residual

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::on_keys]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.on_keys
  (self : ahead.Ahead) (h : holder.Holder) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let keys ← ahead.Ahead.points self h
  let s := alloc.vec.Vec.deref keys.k
  ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s
  let g ← holder.Holder.group h
  let i ← holder.Holder.me h
  let s1 := alloc.vec.Vec.deref self.audited
  let s2 := alloc.vec.Vec.deref keys.k
  let r ← case.keys (g, h.keys.terms, i) self.source s1 s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (case1, shadow) := val
    ok (core.result.Result.Ok (case1, shadow, alloc.vec.Vec.new Std.U8))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
      (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
      residual

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::on_audit]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.on_audit
  (self : ahead.Ahead) (h : holder.Holder) (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let i := Slice.len request
  if i = 1#usize
  then
    let i1 ← Slice.index_usize request 0#usize
    if i1 = case.AUDIT
    then ahead.Ahead.on_sums self h
    else
      let i2 := Slice.len request
      if i2 = 1#usize
      then
        let i3 ← Slice.index_usize request 0#usize
        if i3 = case.KEYS
        then
          if self.single
          then ahead.Ahead.on_keys self h
          else ok (core.result.Result.Err seed_engine.Abort.Order)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i1 := Slice.len request
    if i1 = 1#usize
    then
      let i2 ← Slice.index_usize request 0#usize
      if i2 = case.KEYS
      then
        if self.single
        then ahead.Ahead.on_keys self h
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::on_run]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.on_run
  (self : ahead.Ahead) (h : holder.Holder) (run : seed_engine.run.Run)
  (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let i := Slice.len request
  if i != 1#usize
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i1 ← Slice.index_usize request 0#usize
    if i1 != case.CHECK
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let i2 := alloc.vec.Vec.len self.nonces
      let v ← items.upto i2
      let s := alloc.vec.Vec.deref v
      let beside ← ahead.Ahead.described self s
      let s1 := alloc.vec.Vec.deref beside
      let r ←
        case.check seed_engine.run.Run.Insts.Seed_engineFirmAccountRecordSent
          h.keys.terms (self.source, self.digest) s1 run
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (case1, rows) := val
        let i3 ← holder.Holder.me h
        let (r1, _) ←
          case.Rows.sheet
            seed_engine.run.Run.Insts.Seed_engineFirmAccountRecordSent rows i3
            none run
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (case1, val1, beside))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
            (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
          (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
          residual

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::on_dead]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.on_dead
  (self : ahead.Ahead) (h : holder.Holder)
  (p : (seed_engine.run.Run × dead.Own)) (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (run, own) := p
  let b ← core.slice.Slice.is_empty request
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i ← Slice.index_usize request 0#usize
    if i != case.BASIC
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let plan ← seed_engine.run.Run.impl.plan run
      let (r, r1) ← case.row self.source plan request 1#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r2 ← letter.Reader.end r1 request
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r3 ←
            seed_engine.run.dead.Run.basic
              dead.Own.Insts.Seed_engineFirmDisputeHeld run h.keys own val
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s ← seed_engine.run.firm.Run.views run
            let last ← case.last plan s
            let i1 ← holder.Holder.me h
            let r4 ←
              case.basic (h.keys.terms, i1) (self.source, plan, last) val val1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (case1, shadow) := val2
              ok (core.result.Result.Ok (case1, shadow, alloc.vec.Vec.new
                Std.U8))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet
                × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
              (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
            (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet ×
          (alloc.vec.Vec Std.U8)) (core.convert.FromSame seed_engine.Abort)
          residual

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::case]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.case
  (self : ahead.Ahead) (h : holder.Holder) (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  match self.stage with
  | ahead.Stage.Batch _ _ =>
    ok (core.result.Result.Err seed_engine.Abort.Order)
  | ahead.Stage.Dead run own => ahead.Ahead.on_dead self h (run, own) request
  | ahead.Stage.Run run _ => ahead.Ahead.on_run self h run request
  | ahead.Stage.Passed => ahead.Ahead.on_audit self h request
  | ahead.Stage.Over => ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::bury]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.bury
  (self : ahead.Ahead) (run : seed_engine.run.Run) (layout : batch.Layout) :
  Result ((core.result.Result Unit seed_engine.Abort) × ahead.Ahead)
  := do
  let (r, run1) ← ahead.opened run layout self.source.slots
  match r with
  | core.result.Result.Ok aid =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize)
        self.kits
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault draw.OfKit) v
    let kits ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        draw.OfKit.Insts.ZeroizeZeroize) v1
    let z := deref_mut_back v2
    ok (core.result.Result.Ok (),
      {
        self
          with
          stage := (ahead.Stage.Dead run1 { aid, kits }),
          nonces := (alloc.vec.Vec.new (Option ahead.Nonce)),
          kits := z
      })
  | core.result.Result.Err why =>
    ok (core.result.Result.Err why,
      { self with stage := (ahead.Stage.Batch run1 layout) })

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::kill]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.kill
  (self : ahead.Ahead) :
  Result ((core.result.Result Unit seed_engine.Abort) × ahead.Ahead)
  := do
  let (s, s1) := core.mem.replace self.stage ahead.Stage.Over
  match s with
  | ahead.Stage.Batch run layout =>
    ahead.Ahead.bury { self with stage := s1 } run layout
  | ahead.Stage.Dead _ _ =>
    ok (core.result.Result.Ok (), { self with stage := s })
  | ahead.Stage.Run _ _ =>
    ok (core.result.Result.Ok (), { self with stage := s })
  | ahead.Stage.Passed =>
    ok (core.result.Result.Ok (), { self with stage := ahead.Stage.Passed })
  | ahead.Stage.Over =>
    ok (core.result.Result.Ok (), { self with stage := ahead.Stage.Over })

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::account]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.account
  (self : ahead.Ahead) (h : holder.Holder) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × holder.Holder)
  := do
  if self.proved
  then ok (core.result.Result.Err seed_engine.Abort.Used, self, h)
  else
    let b ← core.slice.Slice.is_empty request
    if b
    then
      let r ← ahead.Ahead.case self h request
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (case1, shadow, beside) := val
        let s := alloc.vec.Vec.deref case1
        let s1 := alloc.vec.Vec.deref beside
        let (r1, h1) ←
          case.prove h (s, s1) shadow (some { self with proved := true })
        ok (r1, { self with proved := true }, h1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, self, h)
    else
      let i ← Slice.index_usize request 0#usize
      if i = case.BASIC
      then
        let (r, self1) ← ahead.Ahead.kill self
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r1 ← ahead.Ahead.case self1 h request
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (case1, shadow, beside) := val
            let s := alloc.vec.Vec.deref case1
            let s1 := alloc.vec.Vec.deref beside
            let (r2, h1) ←
              case.prove h (s, s1) shadow (some { self1 with proved := true })
            ok (r2, { self1 with proved := true }, h1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r2, self1, h)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r1, self1, h)
      else
        let r ← ahead.Ahead.case self h request
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (case1, shadow, beside) := val
          let s := alloc.vec.Vec.deref case1
          let s1 := alloc.vec.Vec.deref beside
          let (r1, h1) ←
            case.prove h (s, s1) shadow (some { self with proved := true })
          ok (r1, { self with proved := true }, h1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r1, self, h)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::question]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.question
  (self : ahead.Ahead) (h : holder.Holder) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    ahead.Ahead × holder.Holder)
  := do
  let (r, self1) ← ahead.Ahead.kill self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← ahead.whole h request
    if b
    then
      match self1.stage with
      | ahead.Stage.Batch _ _ =>
        ok (core.result.Result.Err seed_engine.Abort.Order, self1, h)
      | ahead.Stage.Dead run own =>
        let g ← frazil.key.Share.impl.group h.share
        let (r1, run1, s) ←
          seed_engine.run.dead.Run.claim
            dead.Own.Insts.Seed_engineFirmDisputeHeld run h.keys (h.signer,
            g.kid) own request
        ok (r1, { self1 with stage := (ahead.Stage.Dead run1 own) },
          { h with signer := s })
      | ahead.Stage.Run _ _ =>
        ok (core.result.Result.Err seed_engine.Abort.Order, self1, h)
      | ahead.Stage.Passed =>
        ok (core.result.Result.Err seed_engine.Abort.Order, self1, h)
      | ahead.Stage.Over =>
        ok (core.result.Result.Err seed_engine.Abort.Order, self1, h)
    else ok (core.result.Result.Err seed_engine.Abort.Test, self1, h)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1, h)

end frazil_robust
