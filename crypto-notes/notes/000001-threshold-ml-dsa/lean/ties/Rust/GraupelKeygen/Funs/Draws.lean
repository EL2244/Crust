-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::draws::places::OPENING]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.OPENING : Std.Usize := 15360#usize

/-- [graupel_keygen::draws::places::MAIN]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.draws.places.MAIN : Std.Usize := 61440#usize

/-- [graupel_keygen::draws::places::OK]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.OK : Result (core.ops.range.Range Std.Usize) := do
  let i ← 2#usize * draws.places.MAIN
  let i1 ← 2#usize * draws.places.MAIN
  let i2 ← i1 + draws.places.OPENING
  ok { start := i, «end» := i2 }

/-- [graupel_keygen::draws::places::LOCK_KEY]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.draws.places.LOCK_KEY : Std.Usize := 960#usize

/-- [graupel_keygen::draws::places::LOCK_KEYS]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.draws.places.LOCK_KEYS : Std.Usize := 5#usize

/-- [graupel_keygen::draws::places::G]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.G : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.OK
  let r1 ← draws.places.OK
  let i ← draws.places.LOCK_KEYS * draws.places.LOCK_KEY
  let i1 ← r1.end + i
  ok { start := r.end, «end» := i1 }

/-- [graupel_keygen::draws::places::G_OK]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.G_OK : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.G
  let r1 ← draws.places.G
  let i ← draws.places.LOCK_KEYS * draws.places.OPENING
  let i1 ← r1.end + i
  ok { start := r.end, «end» := i1 }

/-- [graupel_keygen::draws::places::SIGNING]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.draws.places.SIGNING : Std.Usize := 2816#usize

/-- [graupel_keygen::draws::places::S]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.S : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.G_OK
  let r1 ← draws.places.G_OK
  let i ← r1.end + draws.places.SIGNING
  ok { start := r.end, «end» := i }

/-- [graupel_keygen::draws::places::GAMMA]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.draws.places.GAMMA : Std.Usize := 128#usize

/-- [graupel_keygen::draws::places::A]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.A : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.S
  let r1 ← draws.places.S
  let i ← r1.end + draws.places.GAMMA
  ok { start := r.end, «end» := i }

/-- [graupel_keygen::draws::places::SECRETS]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.SECRETS : Result Std.Usize := do
  let r ← draws.places.A
  ok r.end

/-- [graupel_keygen::draws::places::LONG_GROUPS]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.LONG_GROUPS : Std.Usize := 51#usize

/-- [graupel_keygen::draws::places::SEED_GROUPS]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.SEED_GROUPS : Std.Usize := 3#usize

/-- [graupel_keygen::draws::places::GROUPS]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.GROUPS : Result Std.Usize :=
  draws.places.LONG_GROUPS + draws.places.SEED_GROUPS

/-- [graupel_keygen::draws::places::PROJECTION]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.PROJECTION : Std.Usize := 512#usize

/-- [graupel_keygen::draws::places::BARE_M]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.BARE_M : Result (core.ops.range.Range Std.Usize) := do
  let i ← draws.places.GROUPS
  let i1 ← i + 2#usize
  let i2 ← i1 * draws.places.PROJECTION
  ok { start := 0#usize, «end» := i2 }

/-- [graupel_keygen::draws::places::BARE_M2]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.BARE_M2 : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.BARE_M
  let r1 ← draws.places.BARE_M
  let i ← r1.end + draws.places.PROJECTION
  ok { start := r.end, «end» := i }

/-- [graupel_keygen::draws::places::BARE_M3]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.BARE_M3 : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.BARE_M2
  let r1 ← draws.places.BARE_M2
  let i ← r1.end + draws.places.PROJECTION
  ok { start := r.end, «end» := i }

/-- [graupel_keygen::draws::places::DIGITS]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.draws.places.DIGITS : Std.Usize := 4364#usize

/-- [graupel_keygen::draws::places::BARE_N]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.BARE_N : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.BARE_M3
  let r1 ← draws.places.BARE_M3
  let i ← r1.end + draws.places.DIGITS
  ok { start := r.end, «end» := i }

/-- [graupel_keygen::draws::places::BARE_GAMMA]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.BARE_GAMMA : Result (core.ops.range.Range Std.Usize) := do
  let r ← draws.places.BARE_N
  let r1 ← draws.places.BARE_N
  let i ← r1.end + draws.places.GAMMA
  ok { start := r.end, «end» := i }

/-- [graupel_keygen::draws::places::SK2]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.SK2 : Result (core.ops.range.Range Std.Usize) := do
  let i ← 2#usize * draws.places.MAIN
  ok { start := draws.places.MAIN, «end» := i }

/-- [graupel_keygen::draws::places::SK]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.SK : core.ops.range.Range Std.Usize :=
  { start := 0#usize, «end» := draws.places.MAIN }

/-- [graupel_keygen::draws::gauss_from]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.gauss_from
  (stream : moulin_core.hash.Stream) :
  Result (Std.I128 × moulin_core.hash.Stream)
  := do
  let bytes := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let (stream1, s1) ← moulin_core.hash.Stream.fill stream s
  let bytes1 := to_slice_mut_back s1
  let i ← graupel.sampler.gauss bytes1
  let i1 ← lift (IScalar.cast .I128 i)
  ok (i1, stream1)

/-- [graupel_keygen::draws::chain]: loop body 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.chain_loop0.body
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × Std.I128) (moulin_core.hash.Stream × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, sum))
  | some k =>
    let i ← Array.index_usize graupel.sampler.WEIGHTS k
    let (i1, stream1) ← draws.gauss_from stream
    let i2 ← lift (core.num.I128.wrapping_mul i i1)
    let sum1 ← lift (core.num.I128.wrapping_add sum i2)
    ok (cont (iter1, stream1, sum1))

/-- [graupel_keygen::draws::chain]: loop 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.chain_loop0
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (sum : Std.I128) :
  Result (moulin_core.hash.Stream × Std.I128)
  := do
  loop
    (fun (iter1, stream1, sum1) => draws.chain_loop0.body iter1 stream1 sum1)
    (iter, stream, sum)

/-- [graupel_keygen::draws::chain]: loop body 1:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.chain_loop1.body
  (named : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × Std.I128) (Std.I128 × moulin_core.hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, stream))
  | some k =>
    let i ← Slice.index_usize named k
    let (i1, stream1) ← draws.gauss_from stream
    let i2 ← lift (core.num.I128.wrapping_mul i i1)
    let sum1 ← lift (core.num.I128.wrapping_add sum i2)
    ok (cont (iter1, stream1, sum1))

/-- [graupel_keygen::draws::chain]: loop 1:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.chain_loop1
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (named : Slice Std.I128) (sum : Std.I128) :
  Result (Std.I128 × moulin_core.hash.Stream)
  := do
  loop
    (fun (iter1, stream1, sum1) => draws.chain_loop1.body named iter1 stream1
      sum1)
    (iter, stream, sum)

/-- [graupel_keygen::draws::chain]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.chain
  (stream : moulin_core.hash.Stream) (first : Std.Usize)
  (named : Slice Std.I128) :
  Result (Std.I128 × moulin_core.hash.Stream)
  := do
  let (stream1, sum) ←
    draws.chain_loop0 { start := 0#usize, «end» := first } stream 0#i128
  let i := Slice.len named
  draws.chain_loop1 { start := 0#usize, «end» := i } stream1 named sum

/-- [graupel_keygen::draws::line]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.line (l : Std.U8) : Result (Array Std.U8 2#usize) := do
  ok (Array.make 2#usize [ 117#u8, l ])

/-- [graupel_keygen::draws::add_draws]: loop body 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.add_draws_loop.body
  (first : Std.Usize) (named : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128)
  (stream : moulin_core.hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × moulin_core.hash.Stream) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (i, stream1) ← draws.chain stream first named
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1, stream1))

/-- [graupel_keygen::draws::add_draws]: loop 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.add_draws_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128)
  (first : Std.Usize) (named : Slice Std.I128)
  (stream : moulin_core.hash.Stream) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1, stream1) => draws.add_draws_loop.body first named iter1
      out1 stream1)
    (iter, out, stream)

/-- [graupel_keygen::draws::add_draws]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.add_draws
  {S : Type} (StreamsInst : draws.Streams S)
  (so_far : core.result.Result Unit moulin_mpc.error.Abort)
  (out : alloc.vec.Vec Std.I128) (streams : S) (l : Std.U8)
  (number : Std.Usize) (count : Std.Usize) (first : Std.Usize)
  (named : Slice Std.I128) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (alloc.vec.Vec
    Std.I128))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch so_far
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← draws.line l
    let s ← lift (Array.to_slice a)
    let i ← lift (UScalar.cast .U16 number)
    let r ← StreamsInst.stream streams s i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ←
        draws.add_draws_loop { start := 0#usize, «end» := count } out first
          named val
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r, out)

/-- [graupel_keygen::draws::add_groups]: loop body 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.add_groups_loop.body
  {S : Type} (StreamsInst : draws.Streams S) (streams : S) (first : Std.Usize)
  (named : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort)
  (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.result.Result
    Unit moulin_mpc.error.Abort) × (alloc.vec.Vec Std.I128))
    ((core.result.Result Unit moulin_mpc.error.Abort) × (alloc.vec.Vec
    Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (done1, out))
  | some group =>
    let (done2, out1) ←
      draws.add_draws StreamsInst done1 out streams 3#u8 group
        draws.places.PROJECTION first named
    ok (cont (iter1, done2, out1))

/-- [graupel_keygen::draws::add_groups]: loop 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.add_groups_loop
  {S : Type} (StreamsInst : draws.Streams S)
  (iter : core.ops.range.Range Std.Usize)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort)
  (out : alloc.vec.Vec Std.I128) (streams : S) (first : Std.Usize)
  (named : Slice Std.I128) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (alloc.vec.Vec
    Std.I128))
  := do
  loop
    (fun (iter1, done2, out1) => draws.add_groups_loop.body StreamsInst streams
      first named iter1 done2 out1)
    (iter, done1, out)

/-- [graupel_keygen::draws::add_groups]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.add_groups
  {S : Type} (StreamsInst : draws.Streams S)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort)
  (out : alloc.vec.Vec Std.I128) (streams : S)
  (groups : Array Std.Usize 2#usize) (first : Std.Usize)
  (named : Slice Std.I128) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (alloc.vec.Vec
    Std.I128))
  := do
  let i ← Array.index_usize groups 0#usize
  let i1 ← Array.index_usize groups 1#usize
  draws.add_groups_loop StreamsInst { start := i, «end» := i1 } done1 out
    streams first named

/-- [graupel_keygen::draws::weights::TIE_HIGH]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.TIE_HIGH : (Std.Usize × (Array Std.I128 1#usize)) :=
  (5#usize, Array.make 1#usize [ 6747#i128 ])

/-- [graupel_keygen::draws::weights::TIE_LOW]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.TIE_LOW : (Std.Usize × (Array Std.I128 1#usize)) :=
  (6#usize, Array.make 1#usize [ 6962#i128 ])

/-- [graupel_keygen::draws::weights::PROJECTION_SEED]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.PROJECTION_SEED : (Std.Usize × (Array Std.I128 1#usize)) :=
  (5#usize, Array.make 1#usize [ 4218#i128 ])

/-- [graupel_keygen::draws::weights::PROJECTION_LONG]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.PROJECTION_LONG : (Std.Usize × (Array Std.I128 2#usize)) :=
  (3#usize, Array.make 2#usize [ 60#i128, 6#i128 ])

/-- [graupel_keygen::draws::projection_masks]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.projection_masks
  {S : Type} (StreamsInst : draws.Streams S) (streams : S) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
    moulin_mpc.error.Abort)
  := do
  let r ← draws.places.BARE_M
  let v := alloc.vec.Vec.with_capacity Std.I128 r.end
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out
  let (i, a) := draws.weights.PROJECTION_LONG
  let s ← lift (Array.to_slice a)
  let (done1, v2) ←
    draws.add_groups StreamsInst (core.result.Result.Ok ()) v1 streams
      (Array.make 2#usize [ 0#usize, draws.places.LONG_GROUPS ]) i s
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out1
  let i1 ← draws.places.GROUPS
  let (i2, a1) := draws.weights.PROJECTION_SEED
  let s1 ← lift (Array.to_slice a1)
  let (done2, v4) ←
    draws.add_groups StreamsInst done1 v3 streams
      (Array.make 2#usize [ draws.places.LONG_GROUPS, i1 ]) i2 s1
  let out2 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out2
  let (i3, a2) := draws.weights.TIE_LOW
  let s2 ← lift (Array.to_slice a2)
  let (done3, v6) ←
    draws.add_draws StreamsInst done2 v5 streams 4#u8 0#usize
      draws.places.PROJECTION i3 s2
  let out3 := deref_mut_back2 v6
  let (v7, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out3
  let (i4, a3) := draws.weights.TIE_HIGH
  let s3 ← lift (Array.to_slice a3)
  let (r1, v8) ←
    draws.add_draws StreamsInst done3 v7 streams 4#u8 1#usize
      draws.places.PROJECTION i4 s3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let out4 := deref_mut_back3 v8
    ok (core.result.Result.Ok out4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.I128)) (core.convert.FromSame
      moulin_mpc.error.Abort) residual

/-- [graupel_keygen::draws::draws]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.draws
  {S : Type} (StreamsInst : draws.Streams S) (streams : S) (l : Std.U8)
  (number : Std.Usize) (count : Std.Usize) (first : Std.Usize)
  (named : Slice Std.I128) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
    moulin_mpc.error.Abort)
  := do
  let v := alloc.vec.Vec.with_capacity Std.I128 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out
  let (r, v2) ←
    draws.add_draws StreamsInst (core.result.Result.Ok ()) v1 streams l number
      count first named
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let out1 := deref_mut_back v2
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.I128)) (core.convert.FromSame
      moulin_mpc.error.Abort) residual

/-- [graupel_keygen::draws::weights::M3]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.M3 : (Std.Usize × (Array Std.I128 1#usize)) :=
  (10#usize, Array.make 1#usize [ 49407927#i128 ])

/-- [graupel_keygen::draws::weights::M2]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.M2 : (Std.Usize × (Array Std.I128 1#usize)) :=
  (9#usize, Array.make 1#usize [ 5764803#i128 ])

/-- [graupel_keygen::draws::weights::GAMMA_NOISE]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.GAMMA_NOISE
  : Result (Std.Usize × (Array Std.I128 1#usize)) := do
  let i ← 650#i128 <<< 43#i32
  ok (19#usize, Array.make 1#usize [ i ])

/-- [graupel_keygen::draws::weights::MASK]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.MASK : (Std.Usize × (Array Std.I128 1#usize)) :=
  (12#usize, Array.make 1#usize [ 5018819977#i128 ])

/-- [graupel_keygen::draws::masks]: loop body 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.masks_loop.body
  {S : Type} (StreamsInst : draws.Streams S) (streams : S)
  (digits_of : Slice Std.Usize) (i : Std.Usize) (a : Array Std.I128 1#usize)
  (iter : core.ops.range.Range Std.Usize)
  (digits : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128)) × (core.result.Result Unit
    moulin_mpc.error.Abort)) ((zeroize.Zeroizing (alloc.vec.Vec Std.I128)) ×
    (core.result.Result Unit moulin_mpc.error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digits, done1))
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) digits
    let i1 ← Slice.index_usize digits_of c
    let s ← lift (Array.to_slice a)
    let (done2, v1) ← draws.add_draws StreamsInst done1 v streams 6#u8 c i1 i s
    let digits1 := deref_mut_back v1
    ok (cont (iter1, digits1, done2))

/-- [graupel_keygen::draws::masks]: loop 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.masks_loop
  {S : Type} (StreamsInst : draws.Streams S)
  (iter : core.ops.range.Range Std.Usize) (streams : S)
  (digits_of : Slice Std.Usize) (i : Std.Usize) (a : Array Std.I128 1#usize)
  (digits : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.I128)) × (core.result.Result
    Unit moulin_mpc.error.Abort))
  := do
  loop
    (fun (iter1, digits1, done2) => draws.masks_loop.body StreamsInst streams
      digits_of i a iter1 digits1 done2)
    (iter, digits, done1)

/-- [graupel_keygen::draws::masks]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.masks
  {S : Type} (StreamsInst : draws.Streams S) (streams : S)
  (digits_of : Slice Std.Usize) :
  Result (core.result.Result draws.Masks moulin_mpc.error.Abort)
  := do
  let noise ← draws.weights.GAMMA_NOISE
  let (i, a) := draws.weights.MASK
  let s ← lift (Array.to_slice a)
  let i1 ← draws.places.SECRETS
  let r ← draws.draws StreamsInst streams 1#u8 0#usize i1 i s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (i2, a1) := noise
    let s1 ← lift (Array.to_slice a1)
    let r1 ←
      draws.draws StreamsInst streams 2#u8 0#usize draws.places.GAMMA i2 s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← draws.projection_masks StreamsInst streams
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (i3, a2) := draws.weights.M2
        let s2 ← lift (Array.to_slice a2)
        let r3 ←
          draws.draws StreamsInst streams 5#u8 0#usize draws.places.PROJECTION
            i3 s2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (i4, a3) := draws.weights.M3
          let s3 ← lift (Array.to_slice a3)
          let r4 ←
            draws.draws StreamsInst streams 5#u8 1#usize
              draws.places.PROJECTION i4 s3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let v := alloc.vec.Vec.with_capacity Std.I128 draws.places.DIGITS
            let digits ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
            let i5 := Slice.len digits_of
            let (digits1, done1) ←
              draws.masks_loop StreamsInst { start := 0#usize, «end» := i5 }
                streams digits_of i a digits (core.result.Result.Ok ())
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch done1
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok
                {
                  secrets := val,
                  gamma_noise := val1,
                  projections := val2,
                  m2 := val3,
                  m3 := val4,
                  digits := digits1
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                draws.Masks (core.convert.FromSame moulin_mpc.error.Abort)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              draws.Masks (core.convert.FromSame moulin_mpc.error.Abort)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            draws.Masks (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          draws.Masks (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        draws.Masks (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      draws.Masks (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [graupel_keygen::draws::{impl graupel_keygen::draws::Streams for moulin_mpc::coins::Coins}::stream]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.moulin_mpc.coins.Coins.Insts.Graupel_keygenDrawsStreams.stream
  (self : moulin_mpc.coins.Coins) (step : Slice Std.U8) (number : Std.U16) :
  Result (core.result.Result moulin_core.hash.Stream moulin_mpc.error.Abort)
  := do
  moulin_mpc.coins.Coins.impl.early self step number

/-- Trait implementation: [graupel_keygen::draws::{impl graupel_keygen::draws::Streams for moulin_mpc::coins::Coins}]
    Source: 'graupel/keygen/src/draws.rs' -/
@[reducible]
def _root_.graupel_keygen.moulin_mpc.coins.Coins.Insts.Graupel_keygenDrawsStreams : draws.Streams
  moulin_mpc.coins.Coins := {
  stream := moulin_mpc.coins.Coins.Insts.Graupel_keygenDrawsStreams.stream
}

/-- [graupel_keygen::draws::places::BARE]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.places.BARE : Result Std.Usize := do
  let r ← draws.places.BARE_GAMMA
  ok r.end

/-- [graupel_keygen::draws::ERROR_TABLE]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.ERROR_TABLE : Array Std.U128 60#usize :=
  Array.make 60#usize [
    156808977427013046211647075679275082875#u128,
    130653995875140742080293366560284774660#u128,
    105969649293187894293922969928205865845#u128,
    83554911407686263013168663942893263031#u128,
    63971402699415707845855750901745058322#u128,
    47509040301445431009280906311688152685#u128,
    34194118443884616139826671122955344927#u128,
    23832445078349189884550592027860402539#u128,
    16074155508013315806712947058855690125#u128,
    10484991107099342303346984120055096428#u128,
    6610875333681013758934274734725032618#u128,
    4027169193355874799532942845697396744#u128,
    2369268735941889712563111813886059743#u128,
    1345696264843706508812251418700293250#u128,
    737668299589731862682959595741229077#u128,
    390153484952746866328918366125837741#u128,
    199050309276574711536116142619833790#u128,
    97937239347651846135016159499721482#u128,
    46462814783000817645300780710480233#u128,
    21250047459970693189253274316996035#u128,
    9367916266838461617734097143750500#u128,
    3980097457219785453886582186091006#u128,
    1629509900981772896260013929108107#u128,
    642810885313376474673717610454227#u128,
    244302220409103763644071670330824#u128,
    89443504277965340109370742796456#u128,
    31543532560032928780809631336719#u128,
    10714655316097684612326777926317#u128,
    3505270941009660788803105467089#u128, 1104364077581947874986603677090#u128,
    335061377094912469806620539416#u128, 97889051315049974152174765894#u128,
    27537192040330307010543560866#u128, 7458659982879738318648534951#u128,
    1945086732121337277135299925#u128, 488356441410371577290645317#u128,
    118042583432823314101817477#u128, 27468157518688477328875496#u128,
    6153123648123023094871378#u128, 1326857410201198489036090#u128,
    275425057492727800408525#u128, 55032863545962913690804#u128,
    10584488158721766114157#u128, 1959462668971744922513#u128,
    349151911384893402575#u128, 59881633450894230486#u128,
    9884771910519805975#u128, 1570456704562250894#u128,
    240140017598359545#u128, 35340747730118555#u128, 5005567404812123#u128,
    682325175930890#u128, 89512652510104#u128, 11301266611873#u128,
    1373137756563#u128, 160559879822#u128, 18065843953#u128, 1954619588#u128,
    201929156#u128, 18475363#u128
    ]

/-- [graupel_keygen::draws::row_error]: loop body 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.row_error_loop.body
  (half : Std.U128) (iter : core.ops.range.Range Std.Usize) (size : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some k =>
    let i ← Array.index_usize draws.ERROR_TABLE k
    let i1 ← lift (core.num.U128.wrapping_sub half i)
    let i2 ← i1 >>> 127#i32
    let i3 ← lift (UScalar.hcast .I64 i2)
    let size1 ← lift (core.num.I64.wrapping_add size i3)
    ok (cont (iter1, size1))

/-- [graupel_keygen::draws::row_error]: loop 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.row_error_loop
  (iter : core.ops.range.Range Std.Usize) (half : Std.U128) (size : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, size1) => draws.row_error_loop.body half iter1 size1)
    (iter, size)

/-- [graupel_keygen::draws::row_error]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.row_error
  (stream : moulin_core.hash.Stream) :
  Result (Std.I64 × moulin_core.hash.Stream)
  := do
  let bytes := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let (stream1, s1) ← moulin_core.hash.Stream.fill stream s
  let bytes1 := to_slice_mut_back s1
  let x ← lift (core.num.U128.from_le_bytes bytes1)
  let half ← x >>> 1#i32
  let i ← lift (x &&& 1#u128)
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← lift (core.num.I64.wrapping_sub 0#i64 i1)
  let sign ← core.hint.black_box i2
  let s2 ← lift (Array.to_slice draws.ERROR_TABLE)
  let i3 := Slice.len s2
  let size ← draws.row_error_loop { start := 0#usize, «end» := i3 } half 0#i64
  let i4 ← lift (size ^^^ sign)
  let i5 ← lift (core.num.I64.wrapping_sub i4 sign)
  ok (i5, stream1)

/-- [graupel_keygen::draws::weights::SEED_ERROR]
    Source: 'graupel/keygen/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.draws.weights.SEED_ERROR : (Std.Usize × (Array Std.I128 2#usize)) :=
  (2#usize, Array.make 2#usize [ 22#i128, 8#i128 ])

/-- [graupel_keygen::draws::seed_errors]: loop body 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.seed_errors_loop.body
  (first : Std.Usize) (named : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) out
    let (i, stream1) ← draws.chain stream first named
    let i1 ← lift (IScalar.cast .I64 i)
    let v1 ← alloc.vec.Vec.push v i1
    let out1 := deref_mut_back v1
    ok (cont (iter1, stream1, out1))

/-- [graupel_keygen::draws::seed_errors]: loop 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.seed_errors_loop
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (first : Std.Usize) (named : Slice Std.I128)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, stream1, out1) => draws.seed_errors_loop.body first named
      iter1 stream1 out1)
    (iter, stream, out)

/-- [graupel_keygen::draws::seed_errors]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.seed_errors
  (stream : moulin_core.hash.Stream) (count : Std.Usize) (first : Std.Usize)
  (named : Slice Std.I128) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  let v := alloc.vec.Vec.with_capacity Std.I64 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  draws.seed_errors_loop { start := 0#usize, «end» := count } stream first
    named out

/-- [graupel_keygen::draws::table_errors]: loop body 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.draws.table_errors_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) out
    let (i, stream1) ← draws.row_error stream
    let v1 ← alloc.vec.Vec.push v i
    let out1 := deref_mut_back v1
    ok (cont (iter1, stream1, out1))

/-- [graupel_keygen::draws::table_errors]: loop 0:
    Source: 'graupel/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.graupel_keygen.draws.table_errors_loop
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, stream1, out1) => draws.table_errors_loop.body iter1 stream1
      out1)
    (iter, stream, out)

/-- [graupel_keygen::draws::table_errors]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.table_errors
  (stream : moulin_core.hash.Stream) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  let v := alloc.vec.Vec.with_capacity Std.I64 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  draws.table_errors_loop { start := 0#usize, «end» := count } stream out

/-- [graupel_keygen::draws::row_errors]:
    Source: 'graupel/keygen/src/draws.rs' -/
def _root_.graupel_keygen.draws.row_errors
  {S : Type} (StreamsInst : draws.Streams S) (streams : S) (r : Std.Usize)
  (count : Std.Usize) (seed_row : Bool) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
    moulin_mpc.error.Abort)
  := do
  if seed_row
  then
    let a ← draws.line 8#u8
    let s ← lift (Array.to_slice a)
    let i ← lift (UScalar.cast .U16 r)
    let r1 ← StreamsInst.stream streams s i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (i1, a1) := draws.weights.SEED_ERROR
      let s1 ← lift (Array.to_slice a1)
      let z ← draws.seed_errors val count i1 s1
      ok (core.result.Result.Ok z)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
        moulin_mpc.error.Abort) residual
  else
    let a ← draws.line 7#u8
    let s ← lift (Array.to_slice a)
    let i ← lift (UScalar.cast .U16 r)
    let r1 ← StreamsInst.stream streams s i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let z ← draws.table_errors val count
      ok (core.result.Result.Ok z)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
        moulin_mpc.error.Abort) residual

end graupel_keygen
