-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedPieces.Types
import Rust.RimeEarnedPieces.Funs.PiecesDescribe
import Rust.RimeEarnedPieces.Funs.PiecesRecord
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::load::mac]:
    Source: 'rime-earned/src/pieces/load.rs' -/
def _root_.rime_earned.pieces.load.mac
  (seed : Array Std.U8 64#usize) (i : Std.U16) (g : group.Group)
  (first : Array Std.U8 64#usize) (seeds : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let s2 ← lift (Array.to_slice g.did)
  let f3 ← frame.Framed.part f2 s2
  let s3 ← lift (Array.to_slice g.gid)
  let f4 ← frame.Framed.part f3 s3
  let s4 ← lift (Array.to_slice first)
  let f5 ← frame.Framed.part f4 s4
  let f6 ← frame.Framed.part f5 seeds
  frame.Framed.secret 64#usize f6

/-- [rime_earned::pieces::load::close_box]:
    Source: 'rime-earned/src/pieces/load.rs' -/
def _root_.rime_earned.pieces.load.close_box
  (seed : Array Std.U8 64#usize) (i : Std.U16) (g : group.Group)
  (first : Array Std.U8 64#usize) (seeds : Slice Std.U8) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let mac ← pieces.load.mac seed i g first seeds
  let s ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) mac ()
  let f2 ← frame.Framed.part f1 s2
  let i1 := Slice.len seeds
  let hidden ← frame.Framed.stream f2 i1
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hidden)
  let s4 ← capped.wipe.xor s3 seeds
  let v := deref_mut_back s4
  let s5 := alloc.vec.Vec.deref v
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) mac ()
  let v1 ← pack.join s5 s6
  capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1

/-- [rime_earned::pieces::load::open_box]:
    Source: 'rime-earned/src/pieces/load.rs' -/
def _root_.rime_earned.pieces.load.open_box
  (seed : Array Std.U8 64#usize) (i : Std.U16) (g : group.Group)
  (first : Array Std.U8 64#usize) (boxed : Slice Std.U8) :
  Result (core.result.Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i1 := Slice.len boxed
  let len ← i1 - 64#usize
  let s ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let f2 ← frame.Framed.part f1 s2
  let seeds ← frame.Framed.stream f2 len
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seeds)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) boxed { «end» := len }
  let s5 ← capped.wipe.xor s3 s4
  let v := deref_mut_back s5
  let s6 := alloc.vec.Vec.deref v
  let w ← pieces.load.mac seed i g first s6
  let s7 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let s8 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let b ← capped.wipe.same s7 s8
  if b
  then ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::pieces::load::load]:
    Source: 'rime-earned/src/pieces/load.rs' -/
def _root_.rime_earned.pieces.load.load
  (seed : Array Std.U8 64#usize) (description : Slice Std.U8)
  (store : Slice Std.U8) (signatures : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← pieces.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← pieces.describe.Description.party_of val seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let «at» ← pieces.record.record_len val.row
      let i := Slice.len store
      let i1 ← «at» + 192#usize
      let i2 ← pieces.family.held val.row
      let i3 ← 32#usize * i2
      let i4 ← i1 + i3
      if i != i4
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let first ← pack.digest_at store «at»
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) store
            { «end» := «at» }
        let r2 ← pieces.record.check val s first signatures
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i5 ← «at» + 64#usize
          let i6 := Slice.len store
          let i7 ← i6 - 64#usize
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) store
              { start := i5, «end» := i7 }
          let r3 ← pieces.load.open_box seed val1 val2 first s1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let a ← pieces.record.salt val.row store
            let s2 := alloc.vec.Vec.deref val3
            let r4 ← pieces.shares.Shares.new val2 a val1 seed s2
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let (shares, drawn) := val4
              let s3 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) drawn ()
              let i8 := Slice.len store
              let i9 ← i8 - 64#usize
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) store
                  { start := i9 }
              let b ← capped.wipe.same s3 s4
              if b
              then
                let a1 ← params.Row.digest val2.row
                let s5 ← lift (Array.to_slice a1)
                let i10 ← pieces.describe.HEAD
                let s6 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                    description { start := 4#usize, «end» := i10 }
                let b1 ← capped.wipe.same s5 s6
                if b1
                then
                  ok (core.result.Result.Ok
                    {
                      g := val2,
                      i := val1,
                      secret := (signer.Secret.Pieces shares)
                    })
                else ok (core.result.Result.Err Abort.Fault)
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
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

end rime_earned
