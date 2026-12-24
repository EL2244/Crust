-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Dealer
import Rust.RimeWider.Funs.Lists
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Party
import Rust.RimeWider.Funs.Sets
import Rust.RimeWider.Funs.Share
import Rust.RimeWider.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::parts::load]:
    Source: 'rime-wider/src/parts.rs' -/
def _root_.rime_wider.parts.load
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (record : Slice Std.U8) (enrolments : Slice (alloc.vec.Vec Std.U8))
  (parcel : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  party.Signer.load_on row seed i record enrolments parcel

/-- [rime_wider::parts::share]:
    Source: 'rime-wider/src/parts.rs' -/
def _root_.rime_wider.parts.share
  (p : party.Signer) (s : Std.U64) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × Std.I64) Abort)
  := do
  let b ← sets.quorum p.g.row.t p.g.row.n s p.i
  if b
  then
    let b1 ← party.Signer.serves p s
    if b1
    then
      let (x, rest) ← party.Signer.share p s
      let s1 := alloc.vec.Vec.deref x
      let v ←
        alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
          core.clone.CloneI64) s1
      let z ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes))) v
      let s2 := alloc.vec.Vec.deref rest
      let v1 ←
        alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
          core.clone.CloneI64) s2
      let z1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes))) v1
      let i ← share.scale p.g.row
      ok (core.result.Result.Ok (z, z1, i))
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::parts::key]: loop body 1:
    Source: 'rime-wider/src/parts.rs' -/
@[rust_loop_body]
def _root_.rime_wider.parts.key_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (l : Std.Usize)
  (high : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some j =>
    let i ← Array.index_usize high j
    let i1 ← I64.Insts.CoreConvertFromU32.from i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t1 l
    let a1 ← Array.update a j i1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v l
    let i2 ← Array.index_usize a2 j
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let (a3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t0 l
    let a4 ← Array.update a3 j i3
    let v1 := index_mut_back1 a4
    let v2 := index_mut_back a1
    ok (cont (iter1, v2, v1))

/-- [rime_wider::parts::key]: loop 1:
    Source: 'rime-wider/src/parts.rs' -/
@[rust_loop]
def _root_.rime_wider.parts.key_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize))
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (high : Array Std.U32 256#usize) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => parts.key_loop0_loop0.body v l high iter1 t11
      t01)
    (iter, t1, t0)

/-- [rime_wider::parts::key]: loop body 0:
    Source: 'rime-wider/src/parts.rs' -/
@[rust_loop_body]
def _root_.rime_wider.parts.key_loop0.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some l =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 32#usize }
    let i ← 320#usize * l
    let high ← mldsa.encode.unpack s i 10#u32
    let (t11, t01) ←
      parts.key_loop0_loop0 { start := 0#usize, «end» := 256#usize } v1 t1 t0 l
        high
    ok (cont (iter1, t11, t01))

/-- [rime_wider::parts::key]: loop 0:
    Source: 'rime-wider/src/parts.rs' -/
@[rust_loop]
def _root_.rime_wider.parts.key_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => parts.key_loop0.body v v1 iter1 t11 t01)
    (iter, t1, t0)

/-- [rime_wider::parts::key]:
    Source: 'rime-wider/src/parts.rs' -/
def _root_.rime_wider.parts.key
  (g : group.Group) :
  Result ((Array Std.U8 32#usize) × (alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      g.pk { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a := Array.repeat 256#usize 0#i64
  let t1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      params.K
  let a1 := Array.repeat 256#usize 0#i64
  let t0 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 params.K
  let rho1 := to_slice_mut_back s2
  let (t11, t01) ←
    parts.key_loop0 { start := 0#usize, «end» := params.K } g.pk g.low t1 t0
  ok (rho1, t11, t01)

/-- [rime_wider::parts::pair_key]:
    Source: 'rime-wider/src/parts.rs' -/
def _root_.rime_wider.parts.pair_key
  (p : party.Signer) (j : Std.U16) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) Abort)
  := do
  if j = 0#u16
  then ok (core.result.Result.Err Abort.Refused)
  else
    if j > p.g.row.n
    then ok (core.result.Result.Err Abort.Refused)
    else
      if j = p.i
      then ok (core.result.Result.Err Abort.Refused)
      else
        let i ← j - 1#u16
        let i1 ← lift (core.convert.num.FromUsizeU16.from i)
        let w ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (wipe.Wiped (Array Std.U8 32#usize))) p.keys i1
        let s ← lift (Array.to_slice w)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let z ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
        ok (core.result.Result.Ok z)

/-- [rime_wider::parts::unchecked]:
    Source: 'rime-wider/src/parts.rs' -/
def _root_.rime_wider.parts.unchecked
  (g : group.Group) (i : Std.U16) (seeds : Slice Std.U8) (mine : Slice Std.U64)
  :
  Result (core.result.Result party.Signer Abort)
  := do
  let (e, every) ←
    match g.row.estimates with
    | params.Estimates.Every _ _ => ok (g.row.estimates, true)
    | params.Estimates.Family _ _ => ok (g.row.estimates, false)
  let i1 := Slice.len mine
  if i1 = 1#usize
  then
    if g.row.family = 0#usize
    then
      if every
      then
        let i2 ← Slice.index_usize mine 0#usize
        party.Signer.for_set { g with row := { g.row with estimates := e } } i
          seeds i2
      else
        party.Signer.unchecked { g with row := { g.row with estimates := e } }
          i seeds
    else
      party.Signer.unchecked { g with row := { g.row with estimates := e } } i
        seeds
  else
    party.Signer.unchecked { g with row := { g.row with estimates := e } } i
      seeds

/-- [rime_wider::parts::load_checking]:
    Source: 'rime-wider/src/parts.rs' -/
def _root_.rime_wider.parts.load_checking
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (record : Slice Std.U8) (enrolments : Slice (alloc.vec.Vec Std.U8))
  (parcel : Slice Std.U8) (sets1 : Slice Std.U64) :
  Result (core.result.Result party.Signer Abort)
  := do
  let b ← params.Row.tested row
  if b
  then
    let r ← params.Row.Insts.CoreCloneClone.clone row
    let r1 ← dealer.trusted r record enrolments
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if i = 0#u16
      then ok (core.result.Result.Err Abort.Refused)
      else
        if i > val.row.n
        then ok (core.result.Result.Err Abort.Refused)
        else
          let b1 ← core.slice.Slice.is_empty sets1
          if b1
          then ok (core.result.Result.Err Abort.Refused)
          else
            let b2 ← lists.quorums val.row.t val.row.n sets1 i
            if b2
            then
              let r2 ← party.opened val seed i parcel
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let mine ← lists.with sets1 i
                let i1 := alloc.vec.Vec.len val1
                let i2 ← i1 - 64#usize
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) val1
                    { «end» := i2 }
                let s1 := alloc.vec.Vec.deref mine
                let r3 ← parts.unchecked val i s s1
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 mine
                  let s2 := alloc.vec.Vec.deref mine
                  let b3 ←
                    party.Signer.checked_in { val2 with «only» := (some v) } s2
                  if b3
                  then
                    ok (core.result.Result.Ok { val2 with «only» := (some v) })
                  else ok (core.result.Result.Err Abort.Check)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    party.Signer (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  party.Signer (core.convert.FromSame Abort) residual
            else ok (core.result.Result.Err Abort.Refused)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        party.Signer (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Refused)

end rime_wider
