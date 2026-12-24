-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Fq
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::mldsa::ball::BALL_DRAWS]
    Source: 'aggregate/flat-verify/src/mldsa/ball.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.mldsa.ball.BALL_DRAWS : Std.Usize := 1024#usize

/-- [aggregate_flat_verify_203::mldsa::ball::sample_in_ball]: loop body 0:
    Source: 'aggregate/flat-verify/src/mldsa/ball.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.mldsa.ball.sample_in_ball_loop.body
  (signs : Array Std.U8 8#usize) (stream : mldsa.keccak.Stream)
  (c : Array Std.U32 256#usize) (placed : Std.Usize) (drawn : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U32 256#usize) ×
    Std.Usize × Std.Usize) ((Array Std.U32 256#usize) × Std.Usize))
  := do
  if placed < mldsa.TAU
  then
    if drawn < mldsa.ball.BALL_DRAWS
    then
      let (i, stream1) ← mldsa.keccak.Stream.byte stream
      let j ← lift (UScalar.cast .Usize i)
      let i1 ← mldsa.N - mldsa.TAU
      let i2 ← i1 + placed
      let (stream2, c1, placed1) ←
        if j <= i2
        then
          do
          let i3 ← Array.index_usize c j
          let i4 ← mldsa.N - mldsa.TAU
          let i5 ← i4 + placed
          let c2 ← Array.update c i5 i3
          let i6 ← placed / 8#usize
          let i7 ← Array.index_usize signs i6
          let i8 ← placed % 8#usize
          let i9 ← i7 >>> i8
          let i10 ← i9 % 2#u8
          let i11 ← if i10 = 1#u8
                    then fq.Q - 1#u32
                    else ok 1#u32
          let a ← Array.update c2 j i11
          let placed2 ← placed + 1#usize
          ok (stream1, a, placed2)
        else ok (stream1, c, placed)
      let drawn1 ← drawn + 1#usize
      ok (cont (stream2, c1, placed1, drawn1))
    else ok (done (c, placed))
  else ok (done (c, placed))

/-- [aggregate_flat_verify_203::mldsa::ball::sample_in_ball]: loop 0:
    Source: 'aggregate/flat-verify/src/mldsa/ball.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.mldsa.ball.sample_in_ball_loop
  (stream : mldsa.keccak.Stream) (signs : Array Std.U8 8#usize)
  (c : Array Std.U32 256#usize) (placed : Std.Usize) (drawn : Std.Usize) :
  Result ((Array Std.U32 256#usize) × Std.Usize)
  := do
  loop
    (fun (stream1, c1, placed1, drawn1) => mldsa.ball.sample_in_ball_loop.body
      signs stream1 c1 placed1 drawn1)
    (stream, c, placed, drawn)

/-- [aggregate_flat_verify_203::mldsa::ball::sample_in_ball]:
    Source: 'aggregate/flat-verify/src/mldsa/ball.rs' -/
def _root_.aggregate_flat_verify_203.mldsa.ball.sample_in_ball
  (challenge : Array Std.U8 48#usize) :
  Result (Option (Array Std.U32 256#usize))
  := do
  let x ← mldsa.keccak.Xof.shake256
  let s ← lift (Array.to_slice challenge)
  let x1 ← mldsa.keccak.Xof.with x s
  let stream ← mldsa.keccak.Xof.finish x1
  let signs := Array.repeat 8#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut signs)
  let (stream1, s2) ← mldsa.keccak.Stream.squeeze stream s1
  let c := Array.repeat 256#usize 0#u32
  let signs1 := to_slice_mut_back s2
  let (c1, placed) ←
    mldsa.ball.sample_in_ball_loop stream1 signs1 c 0#usize 0#usize
  if placed = mldsa.TAU
  then ok (some c1)
  else ok none

end aggregate_flat_verify_203
