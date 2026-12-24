-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedFixed.Types
import Rust.RimeEarnedFixed.Funs.FixedSetDescribe
import Rust.RimeEarnedFixed.Funs.FixedSetRecord
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::recover::key_id]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.key_id
  (set : mldsa.params.Set) (key : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (i : Std.U16) (j : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 105#u8, 100#u8 ]))
  let f ← frame.hr set s
  let s1 ← lift (Array.to_slice sid)
  let f1 ← frame.Framed.part f s1
  let label ← frame.Framed.public 64#usize f1
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i2 ← lift (core.convert.num.FromU32U16.from i1)
  let i3 ← i2 <<< 8#i32
  let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 i j
  let i5 ← lift (core.convert.num.FromU32U16.from i4)
  let i6 ← i5 <<< 20#i32
  let pair ← i3 + i6
  let a := Array.repeat 136#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      1#usize
  let block ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let out := Array.repeat 64#usize 0#u8
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut block)
  let s3 ← capped.hash.f key frame.ID pair label s2
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let v1 := deref_mut_back s3
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      136#usize)) v1 0#usize
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
      { «end» := 64#usize }
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
  ok (to_slice_mut_back s6)

/-- [rime_earned::fixed_set::recover::own_key]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.own_key
  (set : mldsa.params.Set) (root : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        114#u8, 111#u8, 111#u8, 116#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.hr set s
  let f1 ← frame.Framed.part f root
  let w ← frame.Framed.secret 64#usize f1
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  capped.wipe.cut 32#usize s1 0#usize

/-- [rime_earned::fixed_set::recover::listed_image]: loop body 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.recover.listed_image_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) (i : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i1 ← lift (core.convert.num.FromUsizeU16.from i)
    let i2 ← i1 - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U32 256#usize))) v i2
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v1 l
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i3 ← 736#usize * l
    let s1 ← mldsa.encode.pack a 23#u32 s i3
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::recover::listed_image]: loop 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.recover.listed_image_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) (i : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.recover.listed_image_loop.body v i iter1
      out1)
    (iter, out)

/-- [rime_earned::fixed_set::recover::listed_image]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.listed_image
  (g : group.Group) (i : Std.U16) : Result (alloc.vec.Vec Std.U8) := do
  let i1 ← fixed_set.piece.image_len g.row
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← params.Row.k2 g.row
  fixed_set.recover.listed_image_loop { start := 0#usize, «end» := i2 }
    g.images i out

/-- [rime_earned::fixed_set::recover::drawn]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.drawn
  (m : fixed_set.record.Made) (i : Std.U16) (seed : Slice Std.U8) (r : Std.U8)
  :
  Result (core.result.Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))) Abort)
  := do
  let set ← fixed_set.piece.others m.g.row.t i
  let s := alloc.vec.Vec.deref set
  let key ← fixed_set.piece.piece_key m.g.row seed m.sid s
  let s1 ← fixed_set.piece.shape m.g.row
  let s2 := alloc.vec.Vec.deref set
  let o ← fixed_set.piece.draw m.g.row s1 key m.sid s2 r
  match o with
  | none => ok (core.result.Result.Err Abort.Fault)
  | some x => ok (core.result.Result.Ok x)

/-- [rime_earned::fixed_set::recover::equal]: loop body 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.recover.equal_loop.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (any : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a1 ← Slice.index_usize a i
    let i2 ← Array.index_usize a1 i1
    let i3 ← p / 256#usize
    let i4 ← p % 256#usize
    let a2 ← Slice.index_usize b i3
    let i5 ← Array.index_usize a2 i4
    let i6 ← lift (i2 ^^^ i5)
    let any1 ← lift (any ||| i6)
    ok (cont (iter1, any1))

/-- [rime_earned::fixed_set::recover::equal]: loop 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.recover.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (any : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, any1) => fixed_set.recover.equal_loop.body a b iter1 any1)
    (iter, any)

/-- [rime_earned::fixed_set::recover::equal]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.equal
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result Bool
  := do
  let i := Slice.len a
  let i1 ← 256#usize * i
  let any ←
    fixed_set.recover.equal_loop { start := 0#usize, «end» := i1 } a b 0#i32
  let i2 ← core.hint.black_box any
  ct.open core.core.marker.CopyBool (i2 = 0#i32)

/-- [rime_earned::fixed_set::recover::pairs_match]: loop body 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.recover.pairs_match_loop.body
  (m : fixed_set.record.Made) (i : Std.U16) (secret : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done fine)
  | some l =>
    let i1 ← lift (core.convert.num.FromUsizeU16.from l)
    let i2 ← lift (core.convert.num.FromUsizeBool.from (l > i))
    let place ← i1 - i2
    let i3 ← 32#usize * place
    let key ← capped.wipe.cut 32#usize secret i3
    let a ← fixed_set.recover.key_id m.g.row.set key m.sid i l
    let s ← lift (Array.to_slice a)
    let s1 ← fixed_set.record.Made.key_id m i l
    let b ← capped.wipe.same s s1
    ok (cont (iter1, fine && b))

/-- [rime_earned::fixed_set::recover::pairs_match]: loop 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.recover.pairs_match_loop
  (iter : core.ops.range.Range Std.U16) (m : fixed_set.record.Made)
  (i : Std.U16) (secret : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => fixed_set.recover.pairs_match_loop.body m i secret
      iter1 fine1)
    (iter, fine)

/-- [rime_earned::fixed_set::recover::pairs_match]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.recover.pairs_match
  (m : fixed_set.record.Made) (i : Std.U16) (secret : Slice Std.U8)
  (first : Std.U16) («end» : Std.U16) :
  Result Bool
  := do
  fixed_set.recover.pairs_match_loop { start := first, «end» } m i secret true

/-- [rime_earned::fixed_set::recover::load]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.load
  (m : fixed_set.record.Made) (i : Std.U16) (secret : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) secret { «end» := 32#usize }
  let key ← fixed_set.recover.own_key m.g.row.set s
  let a ← fixed_set.recover.key_id m.g.row.set key m.sid i i
  let s1 ← lift (Array.to_slice a)
  let s2 ← fixed_set.record.Made.key_id m i i
  let own ← capped.wipe.same s1 s2
  let i1 ← 32#usize * m.g.row.t
  let i2 ← m.g.row.t + 1#usize
  let i3 ← 32#usize * i2
  let seed ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) secret { start := i1, «end» := i3 }
  let i4 ← m.g.row.t + 1#usize
  let i5 ← 32#usize * i4
  let i6 ← Slice.index_usize secret i5
  let r ← ct.open core.marker.CopyU8 i6
  if own
  then
    let i7 ← i + 1#u16
    let i8 ← lift (UScalar.cast .U16 m.g.row.t)
    let i9 ← i8 + 1#u16
    let b ← fixed_set.recover.pairs_match m i secret i7 i9
    if b
    then
      if r >= fixed_set.piece.TRIES
      then ok (core.result.Result.Err Abort.Fault)
      else
        let r1 ← fixed_set.recover.drawn m i seed r
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let m1 ← core.hint.black_box m
          let i10 ← core.hint.black_box i
          let s3 ← core.hint.black_box seed
          let i11 ← core.hint.black_box r
          let r2 ← fixed_set.recover.drawn m1 i10 s3 i11
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s4 := alloc.vec.Vec.deref val
            let s5 := alloc.vec.Vec.deref val1
            let b1 ← fixed_set.recover.equal s4 s5
            if b1
            then
              let s6 := alloc.vec.Vec.deref val
              let w ← fixed_set.piece.image m.g.a s6
              let s7 := alloc.vec.Vec.deref w
              let v ← fixed_set.recover.listed_image m.g i
              let s8 := alloc.vec.Vec.deref v
              let b2 ← capped.wipe.same s7 s8
              if b2
              then
                let s9 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                    secret { «end» := 32#usize }
                let s10 ← core.hint.black_box s9
                let twin ← fixed_set.recover.own_key m.g.row.set s10
                let short ← fixed_set.recover.brief m.g i twin
                let s11 := alloc.vec.Vec.deref val1
                let «seal» ← fixed_set.recover.held m.g i twin s11
                let b3 ←
                  fixed_set.recover.Piece.paired
                    { key := key, x := val, short, «seal» } m.g i
                if b3
                then
                  let b4 ←
                    fixed_set.recover.Piece.holds
                      { key := key, x := val, short, «seal» } m.g i
                  if b4
                  then
                    let b5 ← fixed_set.recover.pairs_match m i secret 1#u16 i
                    if b5
                    then
                      ok (core.result.Result.Ok
                        {
                          g := m.g,
                          i,
                          secret :=
                            (signer.Secret.Fixed
                              { key := key, x := val, short, «seal» })
                        })
                    else ok (core.result.Result.Err Abort.Nobody)
                  else ok (core.result.Result.Err Abort.Fault)
                else ok (core.result.Result.Err Abort.Fault)
              else ok (core.result.Result.Err Abort.Fault)
            else ok (core.result.Result.Err Abort.Fault)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              signer.Signer (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            signer.Signer (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Fault)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::fixed_set::recover::open_box]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.open_box
  (seed : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (boxed : Slice Std.U8) :
  Result (core.result.Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i1 := Slice.len boxed
  let len ← i1 - 64#usize
  let s ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let f2 ← frame.Framed.part f1 s2
  let secret ← frame.Framed.stream f2 len
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut secret)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) boxed { «end» := len }
  let s5 ← capped.wipe.xor s3 s4
  let s6 ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f3 ← frame.hk s6
  let s7 ← lift (Array.to_slice seed)
  let f4 ← frame.Framed.part f3 s7
  let s8 ← lift (Array.to_slice gid)
  let f5 ← frame.Framed.part f4 s8
  let f6 ← frame.Framed.word f5 i
  let v := deref_mut_back s5
  let s9 := alloc.vec.Vec.deref v
  let f7 ← frame.Framed.part f6 s9
  let w ← frame.Framed.secret 64#usize f7
  let s10 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let s11 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let b ← capped.wipe.same s10 s11
  if b
  then ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::fixed_set::recover::close_box]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.close_box
  (seed : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (secret : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice gid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.part f3 secret
  let mac ← frame.Framed.public 64#usize f4
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f5 ← frame.hk s3
  let s4 ← lift (Array.to_slice seed)
  let f6 ← frame.Framed.part f5 s4
  let s5 ← lift (Array.to_slice mac)
  let f7 ← frame.Framed.part f6 s5
  let i1 := Slice.len secret
  let hidden ← frame.Framed.stream f7 i1
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hidden)
  let s7 ← capped.wipe.xor s6 secret
  let v := deref_mut_back s7
  let s8 := alloc.vec.Vec.deref v
  let s9 ← lift (Array.to_slice mac)
  pack.join s8 s9

/-- [rime_earned::fixed_set::recover::opened]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.opened
  (seed : Array Std.U8 32#usize) (checked : fixed_set.record.Checked) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← fixed_set.describe.Description.party_of checked.description seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from val)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) checked.boxes i1
    let s := alloc.vec.Vec.deref v
    let r1 ← fixed_set.recover.open_box seed checked.made.g.gid val s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 := alloc.vec.Vec.deref val1
      fixed_set.recover.load checked.made val s1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::recover::named]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.named
  (s : signer.Signer) (description : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let a ← params.Row.digest s.g.row
  let s1 ← lift (Array.to_slice a)
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) description { start := 6#usize, «end» := 70#usize }
  let b ← capped.wipe.same s1 s2
  if b
  then ok (core.result.Result.Ok s)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::fixed_set::recover::recover]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.recover
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← fixed_set.record.check description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← fixed_set.recover.opened seed val
    match r1 with
    | core.result.Result.Ok s => fixed_set.recover.named s description
    | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Fault)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

end rime_earned
