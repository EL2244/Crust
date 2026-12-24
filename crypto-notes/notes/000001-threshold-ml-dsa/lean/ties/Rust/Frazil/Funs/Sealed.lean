-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Key
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.Rule
import Rust.Frazil.Funs.Stock
import Rust.Frazil.Funs.View
import Rust.Frazil.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::sealed::{impl core::ops::drop::Drop for frazil::sealed::Own}::drop]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Own.Insts.CoreOpsDropDrop.drop
  (self : sealed.Own) : Result sealed.Own := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.digest
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.key
  ok { digest := a, key := a1 }

/-- [frazil::sealed::own]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.own
  (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result (Option sealed.Own)
  := do
  let b ← seed_engine.sealed.Keys.sealed keys
  if b
  then
    let a := Array.repeat 64#usize 0#u8
    let a1 := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let z ← key.Share.digest share
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a3 := to_slice_mut_back s2
    let o ← seed_engine.sealed.Keys.own keys a3
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
      let a4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val
      let s4 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let a5 := to_slice_mut_back1 s5
      ok (some { digest := a3, key := a5 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        sealed.Own residual
  else ok none

/-- [frazil::sealed::lock]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.lock
  (p : (Bool × view.Name)) (d : Array Std.U8 64#usize)
  (p1 : (Std.Usize × Std.Usize)) (key1 : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let (sealed1, kit) := p
  let (i, j) := p1
  let v := alloc.vec.Vec.with_capacity Std.U8 130#usize
  let all ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let all1 ←
    if sealed1
    then
      do
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) all
      let v2 ← view.Name.put kit 64#usize v1
      ok (deref_mut_back v2)
    else ok all
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) all1
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 key1
  let all2 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) all2
  let s := alloc.vec.Vec.deref v3
  view.lock d i j s bytes

/-- [frazil::sealed::tag]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.tag
  (key1 : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (d : Array Std.U8 64#usize) (j : Std.Usize) (l : Std.Usize) :
  Result seed_engine.k.K
  := do
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 j)
  let i1 ← lift (UScalar.cast .U8 l)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← seed_engine.hash.prf key1 (Rust.toStr "frazil/seal") s3
  let (k, _) ← seed_engine.k.K.draw s4
  ok k

/-- [frazil::sealed::ORDER]
    Source: 'frazil/src/sealed.rs' -/
@[global_simps, irreducible] def _root_.frazil.sealed.ORDER : Std.Usize := 8#usize

/-- [frazil::sealed::asked]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.asked
  (p : profile.Profile) (body : Slice Std.U8) :
  Result (core.result.Result (profile.Profile × (Slice Std.U8))
    seed_engine.Abort)
  := do
  match p.guards with
  | sealed.Guards.None => ok (core.result.Result.Ok (p, body))
  | sealed.Guards.All => ok (core.result.Result.Ok (p, body))
  | sealed.Guards.Signers _ =>
    let i := Slice.len body
    let i1 ← sealed.ORDER + 4#usize
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i2 ← Slice.index_usize body sealed.ORDER
      let i3 ← sealed.ORDER + 1#usize
      let i4 ← Slice.index_usize body i3
      let i5 ← sealed.ORDER + 2#usize
      let i6 ← Slice.index_usize body i5
      let i7 ← sealed.ORDER + 3#usize
      let i8 ← Slice.index_usize body i7
      let signers ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i2, i4, i6, i8 ]))
      let b ← sealed.Profile.quorum p signers
      if b
      then
        let p1 ← sealed.Profile.with_guards p (sealed.Guards.Signers signers)
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
            { «end» := sealed.ORDER }
        ok (core.result.Result.Ok (p1, s))
      else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::sealed::body]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.body
  (p : profile.Profile) (order : alloc.vec.Vec Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  match p.guards with
  | sealed.Guards.None => ok (core.result.Result.Ok order)
  | sealed.Guards.All => ok (core.result.Result.Ok order)
  | sealed.Guards.Signers signers =>
    let a ← lift (core.num.U32.to_le_bytes signers)
    let s ← lift (Array.to_slice a)
    let order1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 order s
    if signers != 0#u32
    then ok (core.result.Result.Ok order1)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::sealed::widened]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.widened
  (p : profile.Profile) (plain : Std.U32) (without : Std.U64) :
  Result Std.U32
  := do
  let b ← sealed.Profile.sealed p
  if b
  then
    let i ← rule.GUARDS
    let b1 ← rule.holds without i
    if b1
    then profile.Profile.all p
    else ok plain
  else ok plain

/-- [frazil::sealed::guards]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.guards
  (p : profile.Profile) (plain : Std.U32) (without : Std.U64) :
  Result Std.U32
  := do
  match p.guards with
  | sealed.Guards.None => sealed.widened p plain without
  | sealed.Guards.All => sealed.widened p plain without
  | sealed.Guards.Signers signers =>
    let i ← rule.GUARDS
    let b ← rule.holds without i
    if b
    then ok signers
    else sealed.widened p plain without

/-- Trait implementation: [frazil::sealed::{impl core::ops::drop::Drop for frazil::sealed::Own}]
    Source: 'frazil/src/sealed.rs' -/
@[reducible]
def _root_.frazil.sealed.Own.Insts.CoreOpsDropDrop : core.ops.drop.Drop sealed.Own := {
  drop := sealed.Own.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::sealed::seeds]: loop body 0:
    Source: 'frazil/src/sealed.rs' -/
@[rust_loop_body]
def _root_.frazil.sealed.seeds_loop.body
  (share : key.Share) (own : sealed.Own) (a : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec items.Nonce) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Nonce)) (alloc.vec.Vec items.Nonce))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a1 =>
    let a2 := Array.repeat 64#usize 0#u8
    let s ← lift (Array.to_slice share.group.kid)
    let i ← lift (UScalar.cast .U8 share.me)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s2 ← lift (Array.to_slice a)
    let i1 ← lift (UScalar.cast .U16 a1)
    let a3 ← lift (core.num.U16.to_le_bytes i1)
    let s3 ← lift (Array.to_slice a3)
    let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
    let s5 ← seed_engine.hash.prf own.key (Rust.toStr "frazil/seed") s4
    let (s6, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
    let seed := index_mut_back s7
    let (n, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        items.Nonce) v a1
    let v1 := index_mut_back1 { n with seed := (some seed) }
    ok (cont (iter1, v1))

/-- [frazil::sealed::seeds]: loop 0:
    Source: 'frazil/src/sealed.rs' -/
@[rust_loop]
def _root_.frazil.sealed.seeds_loop
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (own : sealed.Own) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec items.Nonce) :
  Result (alloc.vec.Vec items.Nonce)
  := do
  loop
    (fun (iter1, v1) => sealed.seeds_loop.body share own a iter1 v1)
    (iter, v)

/-- [frazil::sealed::seeds]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.seeds
  (share : key.Share) (own : sealed.Own) (made : items.Made) :
  Result items.Made
  := do
  let i := alloc.vec.Vec.len made.nonces
  let v ←
    sealed.seeds_loop { start := 0#usize, «end» := i } share own made.rid
      made.nonces
  ok { made with nonces := v }

/-- [frazil::sealed::serve]: loop body 0:
    Source: 'frazil/src/sealed.rs' -/
@[rust_loop_body]
def _root_.frazil.sealed.serve_loop.body
  (names : Slice view.Name) (signers : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (stock1 : stock.Stock) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stock.Stock × Bool)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize names i
    let s ← lift (Array.to_slice n.batch)
    let o1 ← stock.Stock.batch stock1 s
    match o1 with
    | none => ok (cont (iter1, stock1, out))
    | some b =>
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          stock1 b
      let b1 : Bool ←
        if h.signers = 0#u32
        then ok true
        else
          do
          let h1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              stock.Held) stock1 b
          ok (h1.signers = signers)
      ok (cont (iter1, stock1, out && b1))

/-- [frazil::sealed::serve]: loop 0:
    Source: 'frazil/src/sealed.rs' -/
@[rust_loop]
def _root_.frazil.sealed.serve_loop
  (iter : core.ops.range.Range Std.Usize) (stock1 : stock.Stock)
  (names : Slice view.Name) (signers : Std.U32) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, stock2, out1) => sealed.serve_loop.body names signers iter1
      stock2 out1)
    (iter, stock1, out)

/-- [frazil::sealed::serve]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.serve
  (stock1 : stock.Stock) (names : Slice view.Name) (signers : Std.U32) :
  Result Bool
  := do
  let i := Slice.len names
  sealed.serve_loop { start := 0#usize, «end» := i } stock1 names signers true

end frazil
