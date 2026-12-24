-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.Engine
import Rust.NunatakStatelessKeygen.Funs.Ext
import Rust.NunatakStatelessKeygen.Funs.Extension
import Rust.NunatakStatelessKeygen.Funs.KeygenDisk
import Rust.NunatakStatelessKeygen.Funs.KeygenKey
import Rust.NunatakStatelessKeygen.Funs.KeygenPublished
import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
import Rust.NunatakStatelessKeygen.Funs.KeygenWire
import Rust.NunatakStatelessKeygen.Funs.ZeroizeSrcLib
import Rust.Std.Extra.OptionAsMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::keygen::STACK]
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.STACK : Result Std.Usize := 1#usize <<< 18#i32

/-- [nunatak_stateless::keygen::wipe_pair]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.wipe_pair
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize) :
  Result (Array (Option (Array Std.U8 32#usize)) 4#usize)
  := do
  Array.Insts.ZeroizeZeroize.zeroize (core.option.Option.Insts.ZeroizeZeroize
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
    U8.Insts.ZeroizeDefaultIsZeroes))) pair

/-- [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Run}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Run.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.Product) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.Product)) (alloc.vec.Vec engine.Product))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.Product) v k
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p.x
    let v2 := index_mut_back { p with x := v1 }
    let (p1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.Product) v2 k
    let v3 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p1.y
    let v4 := index_mut_back1 { p1 with y := v3 }
    let (p2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.Product) v4 k
    let v5 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p2.mask
    let v6 := index_mut_back2 { p2 with mask := v5 }
    let (p3, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.Product) v6 k
    let v7 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p3.zero
    let v8 := index_mut_back3 { p3 with zero := v7 }
    ok (cont (iter1, v8))

/-- [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Run}::drop]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Run.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.Product) :
  Result (alloc.vec.Vec engine.Product)
  := do
  loop
    (fun (iter1, v1) => keygen.Run.Insts.CoreOpsDropDrop.drop_loop.body iter1
      v1)
    (iter, v)

/-- [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Run}::drop]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Run.Insts.CoreOpsDropDrop.drop
  (self : keygen.Run) : Result keygen.Run := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let a1 ← keygen.wipe_pair self.pair
  let i := alloc.vec.Vec.len self.products
  let v ←
    keygen.Run.Insts.CoreOpsDropDrop.drop_loop { start := 0#usize, «end» := i }
      self.products
  ok { self with seeds := a, pair := a1, products := v }

/-- Trait implementation: [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Run}]
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.Run.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Run := {
  drop := keygen.Run.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Done}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Done.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Done) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Done)
    keygen.Done)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (v, index_mut_back) ← Array.index_mut_usize self.pieces j
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, { self with pieces := a }))

/-- [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Done}::drop]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Done.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Done) :
  Result keygen.Done
  := do
  loop
    (fun (iter1, self1) => keygen.Done.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Done}::drop]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Done.Insts.CoreOpsDropDrop.drop
  (self : keygen.Done) : Result keygen.Done := do
  let self1 ←
    keygen.Done.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := params.PARTIES } self
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self1.seeds
  let a1 ← keygen.wipe_pair self1.pair
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self1.cookie
  ok { self1 with seeds := a, pair := a1, cookie := a2 }

/-- Trait implementation: [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Done}]
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.Done.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Done := {
  drop := keygen.Done.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Party}::drop]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.Insts.CoreOpsDropDrop.drop
  (self : keygen.Party) : Result keygen.Party := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.sk
  ok { self with sk := v }

/-- Trait implementation: [nunatak_stateless::keygen::{impl core::ops::drop::Drop for nunatak_stateless::keygen::Party}]
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.Party.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Party := {
  drop := keygen.Party.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::provers_of]: loop body 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.provers_of_loop0_loop0.body
  (windows : Slice engine.Window) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 4#usize))
    (Array Bool 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some e =>
    let w ← Slice.index_usize windows k
    let i ← Array.index_usize w.parties e
    let a ← Array.update seen i true
    ok (cont (iter1, a))

/-- [nunatak_stateless::keygen::provers_of]: loop 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.provers_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (seen : Array Bool 4#usize) (k : Std.Usize) :
  Result (Array Bool 4#usize)
  := do
  loop
    (fun (iter1, seen1) => keygen.provers_of_loop0_loop0.body windows k iter1
      seen1)
    (iter, seen)

/-- [nunatak_stateless::keygen::provers_of]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.provers_of_loop0.body
  (windows : Slice engine.Window) (iter : core.ops.range.Range Std.Usize)
  (seen : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 4#usize))
    (Array Bool 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some k =>
    let seen1 ←
      keygen.provers_of_loop0_loop0 { start := 0#usize, «end» := 3#usize }
        windows seen k
    ok (cont (iter1, seen1))

/-- [nunatak_stateless::keygen::provers_of]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.provers_of_loop0
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (seen : Array Bool 4#usize) :
  Result (Array Bool 4#usize)
  := do
  loop
    (fun (iter1, seen1) => keygen.provers_of_loop0.body windows iter1 seen1)
    (iter, seen)

/-- [nunatak_stateless::keygen::provers_of]: loop body 2:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.provers_of_loop1.body
  (seen : Array Bool 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Array.index_usize seen i
    if b
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::provers_of]: loop 2:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.provers_of_loop1
  (iter : core.ops.range.Range Std.Usize) (seen : Array Bool 4#usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => keygen.provers_of_loop1.body seen iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::provers_of]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.provers_of
  (windows : Slice engine.Window) : Result (alloc.vec.Vec Std.Usize) := do
  let seen := Array.repeat 4#usize false
  let i := Slice.len windows
  let seen1 ←
    keygen.provers_of_loop0 { start := 0#usize, «end» := i } windows seen
  keygen.provers_of_loop1 { start := 0#usize, «end» := params.PARTIES } seen1
    (alloc.vec.Vec.new Std.Usize)

/-- [nunatak_stateless::keygen::proof_bytes]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.proof_bytes (p : engine.Proof) : Result (alloc.vec.Vec Std.U8) := do
  engine.Proof.put p (alloc.vec.Vec.new Std.U8)

/-- [nunatak_stateless::keygen::window_points]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.window_points_loop.body
  (p : engine.Product) (me : Std.Usize) (windows : Slice engine.Window)
  (segment : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some k =>
    let w ← Slice.index_usize windows k
    let i ← Array.index_usize w.parties 0#usize
    let i1 ← Array.index_usize w.parties 1#usize
    let (iter2, fits) ←
      if i != i1
      then
        do
        let i2 ← Array.index_usize w.parties 0#usize
        let i3 ← Array.index_usize w.parties 2#usize
        let b : Bool ←
          if i2 != i3
          then
            do
            let i4 ← Array.index_usize w.parties 1#usize
            let i5 ← Array.index_usize w.parties 2#usize
            ok (i4 != i5)
          else ok false
        ok (iter1, b)
      else ok (iter1, false)
    let fits1 : Bool ←
      if w.segment = segment
      then
        if w.lo < w.hi
        then if w.hi <= keygen.key.VALUES
             then ok fits
             else ok false
        else ok false
      else ok false
    if fits1
    then
      let i2 ← Array.index_usize w.parties 0#usize
      if i2 >= params.PARTIES
      then ok (done (core.result.Result.Err Abort.Malformed))
      else
        let i3 ← Array.index_usize w.parties 1#usize
        if i3 >= params.PARTIES
        then ok (done (core.result.Result.Err Abort.Malformed))
        else
          let i4 ← Array.index_usize w.parties 2#usize
          if i4 >= params.PARTIES
          then ok (done (core.result.Result.Err Abort.Malformed))
          else
            let i5 ← Array.index_usize w.parties 0#usize
            if i5 = me
            then
              let v ← engine.points p me w.lo w.hi
              let out1 ← alloc.vec.Vec.push out v
              ok (cont (iter2, out1))
            else
              let i6 ← Array.index_usize w.parties 1#usize
              if i6 = me
              then
                let v ← engine.points p me w.lo w.hi
                let out1 ← alloc.vec.Vec.push out v
                ok (cont (iter2, out1))
              else
                let i7 ← Array.index_usize w.parties 2#usize
                if i7 = me
                then
                  let v ← engine.points p me w.lo w.hi
                  let out1 ← alloc.vec.Vec.push out v
                  ok (cont (iter2, out1))
                else ok (cont (iter2, out))
    else ok (done (core.result.Result.Err Abort.Malformed))

/-- [nunatak_stateless::keygen::window_points]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.window_points_loop
  (iter : core.ops.range.Range Std.Usize) (p : engine.Product) (me : Std.Usize)
  (windows : Slice engine.Window) (segment : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort)
  := do
  loop
    (fun (iter1, out1) => keygen.window_points_loop.body p me windows segment
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::window_points]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.window_points
  (p : engine.Product) (me : Std.Usize) (windows : Slice engine.Window)
  (segment : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort)
  := do
  let i := Slice.len windows
  keygen.window_points_loop { start := 0#usize, «end» := i } p me windows
    segment (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [nunatak_stateless::keygen::goes_on]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.goes_on (reply : keygen.wire.Reply) : Result Bool := do
  match reply with
  | keygen.wire.Reply.Hello _ => ok false
  | keygen.wire.Reply.Deal _ => ok false
  | keygen.wire.Reply.Accept _ _ => ok true
  | keygen.wire.Reply.Complaint _ => ok false
  | keygen.wire.Reply.Missing _ => ok false
  | keygen.wire.Reply.Forward _ => ok false
  | keygen.wire.Reply.Commit _ _ => ok true
  | keygen.wire.Reply.Proof _ _ => ok true
  | keygen.wire.Reply.Complain _ => ok false
  | keygen.wire.Reply.ProofSig _ => ok false
  | keygen.wire.Reply.Ends _ _ => ok true
  | keygen.wire.Reply.Vector _ _ => ok true
  | keygen.wire.Reply.Final _ _ => ok false
  | keygen.wire.Reply.Given _ => ok false
  | keygen.wire.Reply.Marks _ _ _ => ok false

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::on]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.on
  (me : Std.Usize) (purpose : keygen.seeds.Purpose)
  (identity_sk : Slice Std.U8) (disk : keygen.disk.Disk) :
  Result (core.result.Result keygen.Party Abort)
  := do
  if me >= params.PARTIES
  then ok (core.result.Result.Err Abort.Key)
  else
    let b ← keygen.seeds.Purpose.well_formed purpose
    if b
    then
      let o ← ext.secret_hash identity_sk
      match o with
      | none => ok (core.result.Result.Err Abort.Key)
      | some tr =>
        let v ← Array.index_usize purpose.identities me
        let s := alloc.vec.Vec.deref v
        let a ← ext.identity_hash s
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 tr a
        if b1
        then
          let pi ← keygen.seeds.Purpose.digest purpose
          if disk.rules != purpose.rules
          then ok (core.result.Result.Err Abort.Key)
          else
            let b2 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                disk.purpose pi
            if b2
            then ok (core.result.Result.Err Abort.Key)
            else
              if disk.me != me
              then ok (core.result.Result.Err Abort.Key)
              else
                let a1 ←
                  core.array.CloneArray.clone (core.clone.CloneallocvecVec
                    core.clone.CloneU8) purpose.identities
                let v1 ←
                  alloc.slice.Slice.to_vec core.clone.CloneU8 identity_sk
                ok (core.result.Result.Ok
                  {
                    me,
                    ids := a1,
                    purpose := pi,
                    sk := v1,
                    disk,
                    served :=
                      (Array.make 4#usize [
                        alloc.vec.Vec.new (Array Std.U8 64#usize),
                        alloc.vec.Vec.new (Array Std.U8 64#usize),
                        alloc.vec.Vec.new (Array Std.U8 64#usize),
                        alloc.vec.Vec.new (Array Std.U8 64#usize)
                        ]),
                    run := none,
                    done := none
                  })
        else ok (core.result.Result.Err Abort.Key)
    else ok (core.result.Result.Err Abort.Key)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::drawn]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.drawn
  (me : Std.Usize) (purpose : keygen.seeds.Purpose)
  (identity_sk : Slice Std.U8) (draw : Std.U8) (fresh : Array Std.U8 32#usize)
  :
  Result (core.result.Result keygen.Party Abort)
  := do
  let pi ← keygen.seeds.Purpose.digest purpose
  let sigma ← keygen.seeds.purpose_seed identity_sk pi draw fresh
  let disk ←
    keygen.disk.Disk.start purpose.rules pi me draw (draw > 0#u8) sigma
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) sigma
  keygen.Party.on me purpose identity_sk disk

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::new]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.new
  (me : Std.Usize) (purpose : keygen.seeds.Purpose)
  (identity_sk : Slice Std.U8) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result keygen.Party Abort)
  := do
  keygen.Party.drawn me purpose identity_sk 0#u8 fresh

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::redraw]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.redraw
  (me : Std.Usize) (purpose : keygen.seeds.Purpose)
  (identity_sk : Slice Std.U8) (draw : Std.U8) (fresh : Array Std.U8 32#usize)
  :
  Result (core.result.Result keygen.Party Abort)
  := do
  if draw = 0#u8
  then ok (core.result.Result.Err Abort.Key)
  else
    if draw >= params.DRAWS
    then ok (core.result.Result.Err Abort.Key)
    else keygen.Party.drawn me purpose identity_sk draw fresh

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::after_loss]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.after_loss
  (me : Std.Usize) (purpose : keygen.seeds.Purpose)
  (identity_sk : Slice Std.U8) (disk : Slice Std.U8) :
  Result (core.result.Result keygen.Party Abort)
  := do
  let r ← keygen.disk.Disk.head disk
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    keygen.Party.on me purpose identity_sk { val with lost := true }
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Party (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::replies_fit]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.replies_fit (r : Slice (alloc.vec.Vec Std.U32)) : Result Bool := do
  let i := Slice.len r
  if i = 4#usize
  then
    let v ← Slice.index_usize r 0#usize
    let i1 := alloc.vec.Vec.len v
    if i1 = keygen.key.VALUES
    then
      let v1 ← Slice.index_usize r 1#usize
      let i2 := alloc.vec.Vec.len v1
      if i2 = keygen.key.VALUES
      then
        let v2 ← Slice.index_usize r 2#usize
        let i3 := alloc.vec.Vec.len v2
        let i4 ← keygen.key.VALUES + keygen.key.RHO_VALUES
        if i3 = i4
        then
          let v3 ← Slice.index_usize r 3#usize
          let i5 := alloc.vec.Vec.len v3
          ok (i5 = params.COMMIT_LEN)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::ending]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.ending_loop.body
  (replies : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let v1 ← Slice.index_usize replies k
    let s := alloc.vec.Vec.deref v1
    let v2 ← keygen.key.next_view v s
    ok (cont (iter1, v2))

/-- [nunatak_stateless::keygen::ending]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.ending_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U32)) (v : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, v1) => keygen.ending_loop.body replies iter1 v1)
    (iter, v)

/-- [nunatak_stateless::keygen::ending]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.ending
  (purpose : Array Std.U8 64#usize) (lambda : Array Std.U8 64#usize)
  (replies : Slice (alloc.vec.Vec Std.U32)) :
  Result (Option ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  := do
  let b ← keygen.replies_fit replies
  if b
  then
    let kd0 ← keygen.seeds.first_digest purpose lambda
    let v ← keygen.key.first_view kd0 0#u32
    let i := Slice.len replies
    let v1 ← keygen.ending_loop { start := 0#usize, «end» := i } replies v
    let kd ← keygen.key.final_digest kd0 v1
    let v2 ← Slice.index_usize replies 2#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v2 { start := keygen.key.VALUES }
    let a ← keygen.key.rho_of s
    let v3 ← Slice.index_usize replies 3#usize
    let s1 := alloc.vec.Vec.deref v3
    let v4 ← keygen.key.final_body kd a s1
    ok (some (kd, v4))
  else ok none

/-- [nunatak_stateless::keygen::signing_pairs]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.signing_pairs_loop.body
  (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Option (Array Std.U8 32#usize)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option (Array
    Std.U8 32#usize)) 4#usize)) (Array (Option (Array Std.U8 32#usize))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← Array.index_usize pair j
    match o1 with
    | none => ok (cont (iter1, out))
    | some k =>
      let s ←
        lift (Array.to_slice
          (Array.make 12#usize [
            115#u8, 105#u8, 103#u8, 110#u8, 105#u8, 110#u8, 103#u8, 45#u8,
            112#u8, 97#u8, 105#u8, 114#u8
            ]))
      let a ← keygen.key.signing_key k kd s
      let a1 ← Array.update out j (some a)
      ok (cont (iter1, a1))

/-- [nunatak_stateless::keygen::signing_pairs]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.signing_pairs_loop
  (iter : core.ops.range.Range Std.Usize) (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (out : Array (Option (Array Std.U8 32#usize)) 4#usize) :
  Result (Array (Option (Array Std.U8 32#usize)) 4#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.signing_pairs_loop.body kd pair iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::signing_pairs]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.signing_pairs
  (disk : keygen.disk.Disk) (kd0 : Array Std.U8 64#usize)
  (kd : Array Std.U8 64#usize) :
  Result (Array (Option (Array Std.U8 32#usize)) 4#usize)
  := do
  let pair ← keygen.seeds.pair_keys kd0 disk.me disk.sigma disk.parts
  let out := Array.repeat 4#usize none
  let out1 ←
    keygen.signing_pairs_loop { start := 0#usize, «end» := params.PARTIES } kd
      pair out
  let _ ← keygen.wipe_pair pair
  ok out1

/-- [nunatak_stateless::keygen::pair_names]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.pair_names_loop.body
  (kd0 : Array Std.U8 64#usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize)
  (parts : Array (Option keygen.seeds.Part) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U8 64#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    64#usize) 4#usize)) (Array (Array Std.U8 64#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← Array.index_usize parts j
    match o1 with
    | none => ok (cont (iter1, out))
    | some theirs =>
      if j != me
      then
        let mine ← keygen.seeds.part sigma j
        let a ←
          if me < j
          then keys.pair_name kd0 mine theirs.p
          else keys.pair_name kd0 theirs.p mine
        let a1 ← Array.update out j a
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) mine
        ok (cont (iter1, a1))
      else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::pair_names]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.pair_names_loop
  (iter : core.ops.range.Range Std.Usize) (kd0 : Array Std.U8 64#usize)
  (me : Std.Usize) (sigma : Array Std.U8 64#usize)
  (parts : Array (Option keygen.seeds.Part) 4#usize)
  (out : Array (Array Std.U8 64#usize) 4#usize) :
  Result (Array (Array Std.U8 64#usize) 4#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.pair_names_loop.body kd0 me sigma parts iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::pair_names]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.pair_names
  (kd0 : Array Std.U8 64#usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize)
  (parts : Array (Option keygen.seeds.Part) 4#usize) :
  Result (Array (Array Std.U8 64#usize) 4#usize)
  := do
  let out := Array.repeat 4#usize link.UNNAMED
  keygen.pair_names_loop { start := 0#usize, «end» := params.PARTIES } kd0 me
    sigma parts out

/-- [nunatak_stateless::keygen::rebuild]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.rebuild_loop.body
  (disk : keygen.disk.Disk) (kd : Array Std.U8 64#usize)
  (seeds : Array (Array Std.U8 32#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize)) (Array (Array Std.U8 32#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    if j != disk.me
    then
      let a1 ← Array.index_usize seeds j
      let s ←
        lift (Array.to_slice
          (Array.make 12#usize [
            115#u8, 105#u8, 103#u8, 110#u8, 105#u8, 110#u8, 103#u8, 45#u8,
            115#u8, 101#u8, 101#u8, 100#u8
            ]))
      let a2 ← keygen.key.signing_key a1 kd s
      let a3 ← Array.update a j a2
      ok (cont (iter1, a3))
    else ok (cont (iter1, a))

/-- [nunatak_stateless::keygen::rebuild]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.rebuild_loop
  (disk : keygen.disk.Disk) (iter : core.ops.range.Range Std.Usize)
  (kd : Array Std.U8 64#usize) (seeds : Array (Array Std.U8 32#usize) 4#usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, a1) => keygen.rebuild_loop.body disk kd seeds iter1 a1)
    (iter, a)

/-- [nunatak_stateless::keygen::rebuild]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.rebuild
  (disk : keygen.disk.Disk) (list : alloc.vec.Vec keygen.seeds.Header)
  (bytes1 : keygen.seeds.Bytes) (replies : Slice (alloc.vec.Vec Std.U32)) :
  Result (core.result.Result keygen.Done Abort)
  := do
  let lambda ← keygen.seeds.list_digest disk.purpose list
  let o ← keygen.ending disk.purpose lambda replies
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (kd, body) := val
    let kd0 ← keygen.seeds.first_digest disk.purpose lambda
    let v ← Slice.index_usize replies 2#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) v { «end» := keygen.key.VALUES }
    let r1 ← keygen.key.factors s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v1 ← Slice.index_usize replies 2#usize
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U32) v1 { start := keygen.key.VALUES }
      let a ← keygen.key.rho_of s1
      let v2 ← Slice.index_usize replies 3#usize
      let s2 := alloc.vec.Vec.deref v2
      let (pk, t0) ← keygen.published.public_key a s2
      let seeds ← keygen.seeds.set_seeds kd0 list disk.me bytes1
      let a1 ← keygen.key.first_view kd0 0#u32
      let v3 ← Slice.index_usize replies 0#usize
      let s3 := alloc.vec.Vec.deref v3
      let a2 ← keygen.key.pieces seeds disk.me a1 s3 val1
      let a3 := Array.repeat 32#usize 0#u8
      let a4 := Array.repeat 4#usize a3
      let a5 ← keygen.signing_pairs disk kd0 kd
      let a6 ← keygen.pair_names kd0 disk.me disk.sigma disk.parts
      let a7 ← keygen.seeds.cookie_key disk.sigma kd
      let a8 ←
        keygen.rebuild_loop disk { start := 0#usize, «end» := params.PARTIES }
          kd seeds a4
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seeds
      ok (core.result.Result.Ok
        {
          kd,
          kd0,
          body,
          pk,
          t0,
          pieces := a2,
          seeds := a8,
          pair := a5,
          names := a6,
          cookie := a7
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Done (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Done (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::restore]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.restore
  (me : Std.Usize) (purpose : keygen.seeds.Purpose)
  (identity_sk : Slice Std.U8) (disk : Slice Std.U8) :
  Result (core.result.Result keygen.Party Abort)
  := do
  let r ← keygen.disk.Disk.decode disk
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← keygen.Party.on me purpose identity_sk val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← keygen.disk.Disk.sound val1.disk val1.ids
      if b
      then
        match val1.disk.committed with
        | none => ok (core.result.Result.Ok val1)
        | some c =>
          match val1.disk.last with
          | none => ok (core.result.Result.Ok val1)
          | some last =>
            let s := alloc.vec.Vec.deref last.replies
            let r2 ← keygen.rebuild val1.disk c.list c.bytes s
            match r2 with
            | core.result.Result.Ok done1 =>
              let s1 := alloc.vec.Vec.deref done1.body
              let b1 ←
                keygen.disk.Last.sound last val1.ids val1.purpose me 
                  done1.kd s1
              if b1
              then
                ok (core.result.Result.Ok { val1 with done := (some done1) })
              else ok (core.result.Result.Err Abort.Key)
            | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Key)
      else ok (core.result.Result.Err Abort.Key)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Party (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Party (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::name_coordinator]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.name_coordinator
  (self : keygen.Party) (key : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.Party)
  := do
  let «name» ← ext.identity_hash key
  let i := Slice.len key
  if i != ext.ID_PK_LEN
  then ok (core.result.Result.Err Abort.Key, self)
  else
    let s := alloc.vec.Vec.deref self.disk.named
    let b ←
      core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
        core.cmp.PartialEqU8) s «name»
    if b
    then ok (core.result.Result.Ok (), self)
    else
      let i1 := alloc.vec.Vec.len self.disk.named
      if i1 >= keygen.disk.NAMED
      then ok (core.result.Result.Err Abort.Key, self)
      else
        let v ← alloc.vec.Vec.push self.disk.named «name»
        ok (core.result.Result.Ok (),
          { self with disk := { self.disk with named := v } })

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::elsewhere]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.elsewhere
  (self : keygen.Party) (lambda : Array Std.U8 64#usize) : Result Bool := do
  let o ← keygen.disk.Disk.bound self.disk
  match o with
  | none => ok false
  | some b =>
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 b lambda

/-- [nunatak_stateless::keygen::keys_of]: loop body 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.keys_of_loop0_loop0.body
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize) (j : Std.Usize) (g : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)) (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some e =>
    let i ← Array.index_usize g e
    let a1 ← Array.index_usize tags1 j
    let v ← Array.index_usize a1 i
    let v1 ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
        core.clone.CloneU32) v
    let i1 ← Array.index_usize g e
    let _ ← Array.index_usize a j
    massert (i1 < 4#usize)
    let (a2, index_mut_back) ← Array.index_mut_usize a j
    let (v2, index_mut_back1) ← Array.index_mut_usize a2 i1
    let a3 := index_mut_back1 v2
    let a4 := index_mut_back a3
    let (a5, index_mut_back2) ← Array.index_mut_usize a4 j
    let a6 ← Array.update a5 i1 v1
    let a7 := index_mut_back2 a6
    ok (cont (iter1, a7))

/-- [nunatak_stateless::keygen::keys_of]: loop 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.keys_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (j : Std.Usize) (g : Array Std.Usize 2#usize) :
  Result (Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize)
  := do
  loop
    (fun (iter1, a1) => keygen.keys_of_loop0_loop0.body tags1 j g iter1 a1)
    (iter, a)

/-- [nunatak_stateless::keygen::keys_of]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.keys_of_loop0.body
  (disk : keygen.disk.Disk) (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a2 : Array (Array Std.U8 64#usize) 4#usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize) (iter : core.ops.range.Range Std.Usize)
  (a3 : Array (Array Std.U8 32#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Array Std.U8 64#usize) 4#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize) × (Array Bool 4#usize) × (Array (Array Std.U8 64#usize)
    4#usize) × (Array (alloc.vec.Vec Std.U32) 4#usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)) ((Array (Array
    Std.U8 32#usize) 4#usize) × (Array Bool 4#usize) × (Array (Array Std.U8
    64#usize) 4#usize) × (Array (alloc.vec.Vec Std.U32) 4#usize) × (Array
    (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a3, a4, a5, a6, a7))
  | some j =>
    if j != disk.me
    then
      let v ← Array.index_usize a j
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
      massert (j < 4#usize)
      let (v2, index_mut_back) ← Array.index_mut_usize a6 j
      let a8 := index_mut_back v2
      let a9 ← Array.update a8 j v1
      let o1 ← Array.index_usize a1 j
      let a10 ← match o1 with
                | none => ok a3
                | some k => Array.update a3 j k
      let o2 ← Array.index_usize a1 j
      let b := core.option.Option.is_none o2
      let a11 ← Array.update a4 j b
      let a12 ← Array.index_usize a2 j
      let a13 ← Array.update a5 j a12
      let g ← keys.givers disk.me j
      let a14 ←
        keygen.keys_of_loop0_loop0 { start := 0#usize, «end» := 2#usize } tags1
          a7 j g
      ok (cont (iter1, a10, a11, a13, a9, a14))
    else ok (cont (iter1, a3, a4, a5, a6, a7))

/-- [nunatak_stateless::keygen::keys_of]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.keys_of_loop0
  (disk : keygen.disk.Disk) (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a2 : Array (Array Std.U8 64#usize) 4#usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize) (a3 : Array (Array Std.U8 32#usize) 4#usize)
  (a4 : Array Bool 4#usize) (a5 : Array (Array Std.U8 64#usize) 4#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a7 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  :
  Result ((Array (Array Std.U8 32#usize) 4#usize) × (Array Bool 4#usize) ×
    (Array (Array Std.U8 64#usize) 4#usize) × (Array (alloc.vec.Vec Std.U32)
    4#usize) × (Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, a8, a9, a10, a11, a12) => keygen.keys_of_loop0.body disk a a1
      a2 tags1 iter1 a8 a9 a10 a11 a12)
    (iter, a3, a4, a5, a6, a7)

/-- [nunatak_stateless::keygen::keys_of]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.keys_of
  (disk : keygen.disk.Disk) (done1 : keygen.Done)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize) :
  Result (core.result.Result keys.Keys Abort)
  := do
  let s := alloc.vec.Vec.deref done1.pk
  let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s
  match o with
  | none => ok (core.result.Result.Err Abort.Key)
  | some p =>
    let a := Array.repeat 32#usize 0#u8
    let a1 := Array.repeat 4#usize a
    let a2 := Array.repeat 4#usize false
    let a3 := Array.repeat 4#usize link.UNNAMED
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 done1.pk
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneI32 done1.t0
    let a4 ← keys.no_key_tags
    let (a5, a6, a7, a8, a9) ←
      keygen.keys_of_loop0 disk { start := 0#usize, «end» := params.PARTIES }
        done1.pieces done1.pair done1.names tags1 a1 a2 a3
        (Array.make 4#usize [
          alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
          alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32
          ]) a4
    ok (core.result.Result.Ok
      {
        me := disk.me,
        kd := done1.kd,
        seeds := done1.seeds,
        pair := a5,
        lacks := a6,
        names := a7,
        cookie := done1.cookie,
        pieces := a8,
        pk := v,
        «public» := p,
        t0 := v1,
        key_tags := a9,
        rules := disk.rules
      })

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::stored]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.stored
  (self : keygen.Party) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let o ← core.option.Option.as_ref self.done
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← core.option.Option.as_ref self.disk.last
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if val1.finished
      then
        let r ← keygen.keys_of self.disk val val1.tags
        match r with
        | core.result.Result.Ok k => let z ← keys.Keys.encode k
                                     ok (some z)
        | core.result.Result.Err _ => ok none
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) residual

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::published]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.published
  (self : keygen.Party) : Result (Option keygen.published.Published) := do
  let o ← core.option.Option.as_ref self.done
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← core.option.Option.as_ref self.disk.last
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1.replies
      let p ← keygen.published.Published.of val.kd s val1.finals
      ok (some p)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        keygen.published.Published residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      keygen.published.Published residual

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::disk]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.impl.disk
  (self : keygen.Party) : Result keygen.disk.Disk := do
  ok self.disk

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::run_ref]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.run_ref
  (self : keygen.Party) : Result (core.result.Result keygen.Run Abort) := do
  let bound ← keygen.disk.Disk.bound self.disk
  let o ← core.option.Option.as_ref self.run
  match o with
  | none => ok (core.result.Result.Err Abort.Order)
  | some r =>
    let b := core.option.Option.is_none bound
    if b
    then ok (core.result.Result.Ok r)
    else
      let b1 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          bound (some r.lambda)
      if b1
      then ok (core.result.Result.Ok r)
      else ok (core.result.Result.Err Abort.Order)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::on_view]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.on_view
  (self : keygen.Party) (request : keygen.wire.Request)
  («at» : Array Std.U8 64#usize) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← keygen.Party.run_ref self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match request with
    | keygen.wire.Request.Start => ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.Hellos _ =>
      ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.List _ _ _ _ =>
      ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.Forward _ _ =>
      ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.Commit _ _ _ =>
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.v0 «at»
      if b
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok ())
    | keygen.wire.Request.Prove _ _ =>
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.v1 «at»
      if b
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok ())
    | keygen.wire.Request.Ends _ =>
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.ctx «at»
      if b
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok ())
    | keygen.wire.Request.SignProof =>
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.ctx «at»
      if b
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok ())
    | keygen.wire.Request.Cubes _ _ =>
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.ctx «at»
      if b
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok ())
    | keygen.wire.Request.Key _ _ =>
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.v2 «at»
      if b
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok ())
    | keygen.wire.Request.Final _ _ =>
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.v3 «at»
      if b
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok ())
    | keygen.wire.Request.Tags _ _ =>
      ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.Repair _ _ _ _ _ _ =>
      ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.PairWith _ _ =>
      ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.Marks => ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.At _ _ => ok (core.result.Result.Err Abort.Malformed)
    | keygen.wire.Request.Whole _ =>
      ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::marks]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.marks (self : keygen.Party) : Result keygen.wire.Reply := do
  let mark ←
    match self.disk.marked with
    | none => ok none
    | some m =>
      do
      let v ←
        alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone
          m.list
      let c ← keygen.seeds.Certificate.Insts.CoreCloneClone.clone m.certificate
      ok (some (v, c))
  let (o, commits) ←
    match self.disk.committed with
    | none => ok (none, none)
    | some c =>
      do
      let v ←
        alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone
          c.list
      let v1 ←
        alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × (alloc.vec.Vec
          Std.U8))) c.commits
      ok (self.disk.committed, some (v, v1))
  match o with
  | none => ok (keygen.wire.Reply.Marks mark commits none)
  | some c =>
    match self.disk.last with
    | none => ok (keygen.wire.Reply.Marks mark commits none)
    | some l =>
      let v ←
        alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone
          c.list
      let v1 ←
        alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
          core.clone.CloneU32) l.replies
      let v2 ←
        alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × (alloc.vec.Vec
          Std.U8))) l.finals
      ok (keygen.wire.Reply.Marks mark commits (some (v, v1, v2)))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::key_tags]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.key_tags
  (self : keygen.Party) (done1 : keygen.Done) (p : Std.Usize) (w : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let a ← Array.index_usize done1.seeds p
  let v ← Array.index_usize done1.pieces w
  let s := alloc.vec.Vec.deref v
  keygen.key.make_key_tags a done1.kd w s

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::take_parts]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.take_parts_loop.body
  (shown : Array (Option keygen.seeds.Part) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Party) (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Party × Bool)
    (keygen.Party × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, any))
  | some i =>
    let o1 ← Array.index_usize shown i
    match o1 with
    | none => ok (cont (iter1, self, any))
    | some p =>
      if i != self.me
      then
        let (b, a) ← keygen.seeds.keep_part self.disk.parts i p
        if b
        then
          ok (cont (iter1, { self with disk := { self.disk with parts := a } },
            true))
        else
          ok (cont (iter1, { self with disk := { self.disk with parts := a } },
            any))
      else ok (cont (iter1, self, any))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::take_parts]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.take_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Party)
  (shown : Array (Option keygen.seeds.Part) 4#usize) (any : Bool) :
  Result (keygen.Party × Bool)
  := do
  loop
    (fun (iter1, self1, any1) => keygen.Party.take_parts_loop.body shown iter1
      self1 any1)
    (iter, self, any)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::take_parts]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.take_parts
  (self : keygen.Party) (shown : Array (Option keygen.seeds.Part) 4#usize) :
  Result keygen.Party
  := do
  let (self1, any) ←
    keygen.Party.take_parts_loop { start := 0#usize, «end» := params.PARTIES }
      self shown false
  if any
  then
    let (o, as_mut_back) ← core.option.Option.as_mut self1.run
    let (d, o1) ←
      match o with
      | none => let o2 := as_mut_back none
                ok (self1.disk, o2)
      | some run =>
        do
        let _ ← keygen.wipe_pair run.pair
        let a ←
          keygen.seeds.pair_keys run.kd0 self1.me self1.disk.sigma
            self1.disk.parts
        let o2 := as_mut_back (some { run with pair := a })
        ok (self1.disk, o2)
    let (o2, as_mut_back1) ← core.option.Option.as_mut self1.done
    match o2 with
    | none =>
      let o3 := as_mut_back1 none
      ok { self1 with disk := d, run := o1, done := o3 }
    | some done1 =>
      let _ ← keygen.wipe_pair done1.pair
      let a ← keygen.signing_pairs d done1.kd0 done1.kd
      let a1 ← keygen.pair_names done1.kd0 self1.me d.sigma d.parts
      let o3 := as_mut_back1 (some { done1 with pair := a, names := a1 })
      ok { self1 with disk := d, run := o1, done := o3 }
  else ok self1

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::pair_with]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.pair_with_loop.body
  (header : keygen.seeds.Header) (i : Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (d : keygen.disk.Disk)
  (a2 : Array (alloc.vec.Vec (Array Std.U8 64#usize)) 4#usize)
  (o : Option keygen.Run) (o1 : Option keygen.Done) (me : Std.Usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.I32) (a5 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a6 : Array (Array Std.U8 32#usize) 4#usize)
  (a7 : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a8 : Array (Array Std.U8 64#usize) 4#usize) (a9 : Array Std.U8 32#usize)
  (k : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (given : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.wire.Given)) (alloc.vec.Vec keygen.wire.Given))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done given)
  | some w =>
    if w != me
    then
      if w != header.from
      then
        let tags1 ←
          keygen.Party.key_tags
            {
              me := i,
              ids := a,
              purpose := a1,
              sk := v,
              disk := d,
              served := a2,
              run := o,
              done := o1
            }
            {
              kd := a3,
              kd0 := a4,
              body := v1,
              pk := v2,
              t0 := v3,
              pieces := a5,
              seeds := a6,
              pair := a7,
              names := a8,
              cookie := a9
            } header.from w
        let s := alloc.vec.Vec.deref tags1
        let g ← keygen.key.give_one k a3 me header.from w true s
        let given1 ← alloc.vec.Vec.push given g
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
            (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) tags1
        ok (cont (iter1, given1))
      else ok (cont (iter1, given))
    else ok (cont (iter1, given))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::pair_with]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.pair_with_loop
  (header : keygen.seeds.Header) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (a : Array (alloc.vec.Vec Std.U8) 4#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (d : keygen.disk.Disk)
  (a2 : Array (alloc.vec.Vec (Array Std.U8 64#usize)) 4#usize)
  (o : Option keygen.Run) (o1 : Option keygen.Done) (me : Std.Usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.I32) (a5 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a6 : Array (Array Std.U8 32#usize) 4#usize)
  (a7 : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a8 : Array (Array Std.U8 64#usize) 4#usize) (a9 : Array Std.U8 32#usize)
  (given : alloc.vec.Vec keygen.wire.Given) (k : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec keygen.wire.Given)
  := do
  loop
    (fun (iter1, given1) => keygen.Party.pair_with_loop.body header i a a1 v d
      a2 o o1 me a3 a4 v1 v2 v3 a5 a6 a7 a8 a9 k iter1 given1)
    (iter, given)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::pair_with]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.pair_with
  (self : keygen.Party) (header : keygen.seeds.Header)
  (item : keygen.seeds.Item) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let b := core.option.Option.is_none self.done
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let o ←
      keygen.seeds.open_body self.me self.disk.draw self.disk.sigma
        self.purpose self.ids header item
    match o with
    | keygen.seeds.Opened.Ignored =>
      ok (core.result.Result.Err Abort.Order, self)
    | keygen.seeds.Opened.Good b1 =>
      let i := alloc.vec.Vec.len b1
      let i1 ← keygen.seeds.DEAL_BODY
      if i != i1
      then
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) b1
        ok (core.result.Result.Err Abort.Order, self)
      else
        let shown := Array.repeat 4#usize none
        let a := Array.repeat 32#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
        let i2 ← keygen.seeds.DEAL_BODY
        let i3 ← i2 - 32#usize
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) b1 { start := i3 }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) b1
        let a1 := to_slice_mut_back s2
        let shown1 ←
          Array.update shown header.from (some
            ({ draw := header.draw, p := a1 } : keygen.seeds.Part))
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) a1
        let self1 ← keygen.Party.take_parts self shown1
        let _ ← keygen.disk.wipe_parts shown1
        let o1 ← core.option.Option.as_ref self1.done
        match o1 with
        | none => ok (core.result.Result.Err Abort.Order, self1)
        | some d =>
          let o2 ← Array.index_usize d.pair header.from
          match o2 with
          | none =>
            let s3 := alloc.vec.Vec.deref self1.sk
            let s4 ←
              lift (Array.to_slice
                (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
            let s5 := alloc.vec.Vec.deref d.body
            let r ← keygen.seeds.sign s3 self1.ids self1.purpose self.me s4 s5
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              ok (core.result.Result.Ok (keygen.wire.Reply.Final val
                (alloc.vec.Vec.new keygen.wire.Given)), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.wire.Reply (core.convert.FromSame Abort) residual
              ok (r1, self1)
          | some k =>
            let given ←
              keygen.Party.pair_with_loop header
                { start := 0#usize, «end» := params.PARTIES } self1.me
                self1.ids self1.purpose self1.sk self1.disk self1.served
                self1.run self1.done self.me d.kd d.kd0 d.body d.pk d.t0
                d.pieces d.seeds d.pair d.names d.cookie (alloc.vec.Vec.new
                keygen.wire.Given) k
            let s3 := alloc.vec.Vec.deref self1.sk
            let s4 ←
              lift (Array.to_slice
                (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
            let s5 := alloc.vec.Vec.deref d.body
            let r ← keygen.seeds.sign s3 self1.ids self1.purpose self.me s4 s5
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              ok (core.result.Result.Ok (keygen.wire.Reply.Final val given),
                self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.wire.Reply (core.convert.FromSame Abort) residual
              ok (r1, self1)
    | keygen.seeds.Opened.False =>
      ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak_stateless::keygen::add_finals]: loop body 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.add_finals_loop0_loop0.body
  (held : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (known : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done known)
  | some x =>
    if known
    then ok (cont (iter1, true))
    else
      let (i, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) held x
      ok (cont (iter1, i = j))

/-- [nunatak_stateless::keygen::add_finals]: loop 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.add_finals_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) (j : Std.Usize)
  (known : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, known1) => keygen.add_finals_loop0_loop0.body held j iter1
      known1)
    (iter, known)

/-- [nunatak_stateless::keygen::add_finals]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.add_finals_loop0.body
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (body : Slice Std.U8)
  (shown : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let (j, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) shown k
    let (_, sig) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) shown k
    let i := alloc.vec.Vec.len held
    let known ←
      keygen.add_finals_loop0_loop0 { start := 0#usize, «end» := i } held j
        false
    if known
    then ok (cont (iter1, held))
    else
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
      let s1 := alloc.vec.Vec.deref sig
      let b ← keygen.seeds.signed ids purpose j s body s1
      if b
      then
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 sig
        let held1 ← alloc.vec.Vec.push held (j, v)
        ok (cont (iter1, held1))
      else ok (cont (iter1, held))

/-- [nunatak_stateless::keygen::add_finals]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.add_finals_loop0
  (iter : core.ops.range.Range Std.Usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (body : Slice Std.U8)
  (held : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (shown : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, held1) => keygen.add_finals_loop0.body ids purpose body shown
      iter1 held1)
    (iter, held)

/-- [nunatak_stateless::keygen::add_finals]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.add_finals
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (body : Slice Std.U8)
  (held : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (shown : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len shown
  keygen.add_finals_loop0 { start := 0#usize, «end» := i } ids purpose body
    held shown

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::give]: loop body 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.give_loop0_loop0.body
  (self : keygen.Party) (me : Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (d : keygen.disk.Disk)
  (a2 : Array (alloc.vec.Vec (Array Std.U8 64#usize)) 4#usize)
  (o : Option keygen.Run) (o1 : Option keygen.Done) (done1 : keygen.Done)
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.wire.Given)) (keygen.Done × (alloc.vec.Vec keygen.wire.Given)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (done1, out))
  | some w =>
    let o3 ← Array.index_usize done1.pair p
    match o3 with
    | none => ok (cont (iter1, out))
    | some k =>
      if p != self.me
      then
        if w != self.me
        then
          if w != p
          then
            let tags1 ←
              keygen.Party.key_tags
                {
                  me,
                  ids := a,
                  purpose := a1,
                  sk := v,
                  disk := d,
                  served := a2,
                  run := o,
                  done := o1
                } done1 p w
            let i ← keygen.key.full_giver p w
            let s := alloc.vec.Vec.deref tags1
            let g ← keygen.key.give_one k done1.kd self.me p w (i = self.me) s
            let out1 ← alloc.vec.Vec.push out g
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) tags1
            ok (cont (iter1, out1))
          else ok (cont (iter1, out))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::give]: loop 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.give_loop0_loop0
  (self : keygen.Party) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (a : Array (alloc.vec.Vec Std.U8) 4#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (d : keygen.disk.Disk)
  (a2 : Array (alloc.vec.Vec (Array Std.U8 64#usize)) 4#usize)
  (o : Option keygen.Run) (o1 : Option keygen.Done) (done1 : keygen.Done)
  (out : alloc.vec.Vec keygen.wire.Given) (p : Std.Usize) :
  Result (keygen.Done × (alloc.vec.Vec keygen.wire.Given))
  := do
  loop
    (fun (iter1, out1) => keygen.Party.give_loop0_loop0.body self me a a1 v d
      a2 o o1 done1 p iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::give]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.give_loop0.body
  (self : keygen.Party) (me : Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (d : keygen.disk.Disk)
  (a2 : Array (alloc.vec.Vec (Array Std.U8 64#usize)) 4#usize)
  (o : Option keygen.Run) (o1 : Option keygen.Done)
  (iter : core.ops.range.Range Std.Usize) (done1 : keygen.Done)
  (out : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Done ×
    (alloc.vec.Vec keygen.wire.Given)) (alloc.vec.Vec keygen.wire.Given))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some p =>
    let (done2, out1) ←
      keygen.Party.give_loop0_loop0 self
        { start := 0#usize, «end» := params.PARTIES } me a a1 v d a2 o o1 done1
        out p
    ok (cont (iter1, done2, out1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::give]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.give_loop0
  (self : keygen.Party) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (a : Array (alloc.vec.Vec Std.U8) 4#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (d : keygen.disk.Disk)
  (a2 : Array (alloc.vec.Vec (Array Std.U8 64#usize)) 4#usize)
  (o : Option keygen.Run) (o1 : Option keygen.Done) (done1 : keygen.Done)
  (out : alloc.vec.Vec keygen.wire.Given) :
  Result (alloc.vec.Vec keygen.wire.Given)
  := do
  loop
    (fun (iter1, done2, out1) => keygen.Party.give_loop0.body self me a a1 v d
      a2 o o1 iter1 done2 out1)
    (iter, done1, out)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::give]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.Party.give
  (self : keygen.Party) (done1 : keygen.Done) :
  Result (alloc.vec.Vec keygen.wire.Given)
  := do
  keygen.Party.give_loop0 self { start := 0#usize, «end» := params.PARTIES }
    self.me self.ids self.purpose self.sk self.disk self.served self.run
    self.done done1 (alloc.vec.Vec.new keygen.wire.Given)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::sign_final]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.sign_final
  (self : keygen.Party) (done1 : keygen.Done)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (shown : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  match self.done with
  | none =>
    let s := alloc.vec.Vec.deref self.sk
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
    let s2 := alloc.vec.Vec.deref done1.body
    let r ← keygen.seeds.sign s self.ids self.purpose self.me s1 s2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s3 := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s3
      let b := core.option.Option.is_none self.disk.last
      let o ←
        if b
        then
          do
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 val
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ (self.me, v) ] :
              Array (Std.Usize × (alloc.vec.Vec Std.U8)) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let a ← keys.no_key_tags
          let a1 := Array.repeat 4#usize none
          let a2 := Array.repeat 4#usize a1
          ok (some
            ({ replies, finals := ret, tags := a, sums := a2, finished := false
             } : keygen.disk.Last))
        else ok self.disk.last
      let (o1, as_mut_back) ← core.option.Option.as_mut o
      let o2 ←
        match o1 with
        | none => ok (as_mut_back none)
        | some last =>
          do
          let s4 := alloc.vec.Vec.deref done1.body
          let v ← keygen.add_finals self.ids self.purpose s4 last.finals shown
          ok (as_mut_back (some { last with finals := v }))
      let given ←
        keygen.Party.give { self with disk := { self.disk with last := o2 } }
          done1
      ok (core.result.Result.Ok (keygen.wire.Reply.Final val given),
        { self with disk := { self.disk with last := o2 }, done := (some done1)
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
      ok (r1, self)
  | some old =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 old.kd
        done1.kd
    if b
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let s := alloc.vec.Vec.deref self.sk
      let s1 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
      let s2 := alloc.vec.Vec.deref done1.body
      let r ← keygen.seeds.sign s self.ids self.purpose self.me s1 s2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s3 := alloc.vec.Vec.deref val
        ct.open_slice core.marker.CopyU8 s3
        let b1 := core.option.Option.is_none self.disk.last
        let o ←
          if b1
          then
            do
            let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 val
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ (self.me, v) ] :
                Array (Std.Usize × (alloc.vec.Vec Std.U8)) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let a ← keys.no_key_tags
            let a1 := Array.repeat 4#usize none
            let a2 := Array.repeat 4#usize a1
            ok (some
              ({
                 replies,
                 finals := ret,
                 tags := a,
                 sums := a2,
                 finished := false
               } : keygen.disk.Last))
          else ok self.disk.last
        let (o1, as_mut_back) ← core.option.Option.as_mut o
        let o2 ←
          match o1 with
          | none => ok (as_mut_back none)
          | some last =>
            do
            let s4 := alloc.vec.Vec.deref done1.body
            let v ←
              keygen.add_finals self.ids self.purpose s4 last.finals shown
            ok (as_mut_back (some { last with finals := v }))
        let given ←
          keygen.Party.give { self with disk := { self.disk with last := o2 } }
            done1
        ok (core.result.Result.Ok (keygen.wire.Reply.Final val given),
          {
            self
              with
              disk := { self.disk with last := o2 }, done := (some done1)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
        ok (r1, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::prior_bytes]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.prior_bytes
  (self : keygen.Party) : Result (alloc.vec.Vec keygen.seeds.Bytes) := do
  let out := alloc.vec.Vec.with_capacity keygen.seeds.Bytes 3#usize
  let out1 ←
    match self.disk.marked with
    | none => ok out
    | some m =>
      do
      let b ← keygen.seeds.Bytes.Insts.CoreCloneClone.clone m.bytes
      alloc.vec.Vec.push out b
  match self.disk.committed with
  | none => ok out1
  | some c =>
    let b ← keygen.seeds.Bytes.Insts.CoreCloneClone.clone c.bytes
    alloc.vec.Vec.push out1 b

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::keep]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.keep
  (self : keygen.Party) (found : keygen.seeds.Gathered) :
  Result ((core.result.Result keygen.seeds.Held keygen.wire.Reply) ×
    keygen.Party)
  := do
  let self1 ← keygen.Party.take_parts self found.held.parts
  match found.complaint with
  | none =>
    let b ← alloc.vec.Vec.is_empty Global found.missing
    if b
    then ok (core.result.Result.Ok found.held, self1)
    else
      ok (core.result.Result.Err (keygen.wire.Reply.Missing found.missing),
        self1)
  | some c =>
    ok (core.result.Result.Err (keygen.wire.Reply.Complaint c), self1)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::gather]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.gather
  (self : keygen.Party) (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (fwds : Slice keygen.seeds.Forward)
  (prior : alloc.vec.Vec keygen.seeds.Bytes) :
  Result keygen.seeds.Gathered
  := do
  let s := alloc.vec.Vec.deref prior
  keygen.seeds.gather
    {
      me := self.me,
      draw := self.disk.draw,
      sigma := self.disk.sigma,
      purpose := self.purpose,
      ids := self.ids
    } list deals fwds s

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::repair]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.repair
  (self : keygen.Party) (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (fwds : Slice keygen.seeds.Forward)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (finals : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (commits : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let b ← keygen.seeds.list_valid self.ids self.purpose list
  if b
  then
    let lambda ← keygen.seeds.list_digest self.purpose list
    let s := alloc.vec.Vec.deref replies
    let o ← keygen.ending self.purpose lambda s
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed, self)
    | some p =>
      let (_, body) := p
      let b1 ← keygen.Party.elsewhere self lambda
      if b1
      then let r ← keygen.Party.marks self
           ok (core.result.Result.Ok r, self)
      else
        let s1 ←
          lift (Array.to_slice
            (Array.make 6#usize [
              99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
              ]))
        let s2 ← lift (Array.to_slice lambda)
        let i ← keygen.seeds.COMMITS
        let b2 ← keygen.seeds.enough self.ids self.purpose commits s1 s2 i
        if b2
        then
          let s3 ←
            lift (Array.to_slice
              (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
          let s4 := alloc.vec.Vec.deref body
          let i1 ← keygen.seeds.FAULTS + 1#usize
          let b3 ← keygen.seeds.enough self.ids self.purpose finals s3 s4 i1
          if b3
          then
            let v ← keygen.Party.prior_bytes self
            let found ← keygen.Party.gather self list deals fwds v
            let (r, self1) ← keygen.Party.keep self found
            match r with
            | core.result.Result.Ok h =>
              let s5 := alloc.vec.Vec.deref replies
              let r1 ← keygen.rebuild self1.disk list h.bytes s5
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let b4 := core.option.Option.is_none self1.disk.committed
                let o1 ←
                  if b4
                  then
                    do
                    let b5 ←
                      keygen.seeds.Bytes.Insts.CoreCloneClone.clone h.bytes
                    ok (some ({ list, bytes := b5, commits } :
                      keygen.disk.Committed))
                  else ok self1.disk.committed
                keygen.Party.sign_final
                  { self1 with disk := { self1.disk with committed := o1 } }
                  val replies finals
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.wire.Reply (core.convert.FromSame Abort) residual
                ok (r2, self1)
            | core.result.Result.Err reply =>
              ok (core.result.Result.Ok reply, self1)
          else ok (core.result.Result.Err Abort.Order, self)
        else ok (core.result.Result.Err Abort.Order, self)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::tags_in_full]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.tags_in_full
  (self : keygen.Party) («to» : Std.Usize) (about : Std.Usize) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let o ← core.option.Option.as_ref self.done
  match o with
  | none => ok (core.result.Result.Err Abort.Order, self)
  | some d =>
    if «to» = self.me
    then ok (core.result.Result.Err Abort.Order, self)
    else
      if about = self.me
      then ok (core.result.Result.Err Abort.Order, self)
      else
        if «to» = about
        then ok (core.result.Result.Err Abort.Order, self)
        else
          let o1 ← Array.index_usize d.pair «to»
          match o1 with
          | none => ok (core.result.Result.Err Abort.Key, self)
          | some k =>
            let tags1 ← keygen.Party.key_tags self d «to» about
            let s := alloc.vec.Vec.deref tags1
            let given ← keygen.key.give_one k d.kd self.me «to» about true s
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) tags1
            ok (core.result.Result.Ok (keygen.wire.Reply.Given given), self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::finals]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.finals
  (self : keygen.Party) (other : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let r ← keygen.Party.run_ref self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val.t_vector
    if b
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let b1 := core.option.Option.is_none val.factors
      if b1
      then ok (core.result.Result.Err Abort.Order, self)
      else
        let s := alloc.vec.Vec.deref val.t_vector
        let r1 ←
          keygen.key.accept_opening
            {
              me := self.me,
              pair := val.pair,
              kd0 := val.kd0,
              step := keygen.key.STEP_KEY,
              view := val.v3
            } s other tags1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 val.o1
          let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 val.o2
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 val.o3
          let y ←
            lift (Std.Array.to_slice (Array.make 4#usize [ v, v1, v2, val1 ] :
              Array (alloc.vec.Vec Std.U32) 4#usize))
          let ret := alloc.slice.Slice.into_vec y
          let s1 := alloc.vec.Vec.deref ret
          let r2 ← keygen.rebuild self.disk val.list val.held.bytes s1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            keygen.Party.sign_final self val2 ret (alloc.vec.Vec.new (Std.Usize
              × (alloc.vec.Vec Std.U8)))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.wire.Reply (core.convert.FromSame Abort) residual
            ok (r3, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.wire.Reply (core.convert.FromSame Abort) residual
          ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Reply (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::run_mut]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.run_mut
  (self : keygen.Party) :
  Result ((core.result.Result keygen.Run Abort) × (core.result.Result
    keygen.Run Abort → keygen.Party))
  := do
  let bound ← keygen.disk.Disk.bound self.disk
  let (o, as_mut_back) ← core.option.Option.as_mut self.run
  match o with
  | none =>
    let back := fun r => let o1 := as_mut_back none
                         { self with run := o1 }
    ok (core.result.Result.Err Abort.Order, back)
  | some r =>
    let b := core.option.Option.is_none bound
    if b
    then
      let back :=
        fun r1 =>
          let r2 := match r1 with
                    | core.result.Result.Ok r3 => r3
                    | _ => r
          let o1 := as_mut_back (some r2)
          { self with run := o1 }
      ok (core.result.Result.Ok r, back)
    else
      let b1 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          bound (some r.lambda)
      if b1
      then
        let back :=
          fun r1 =>
            let r2 := match r1 with
                      | core.result.Result.Ok r3 => r3
                      | _ => r
            let o1 := as_mut_back (some r2)
            { self with run := o1 }
        ok (core.result.Result.Ok r, back)
      else
        let back := fun r1 => let o1 := as_mut_back o
                              { self with run := o1 }
        ok (core.result.Result.Err Abort.Order, back)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::open_key]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.open_key_loop.body
  (v : alloc.vec.Vec engine.Product) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (square : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done square)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.Product) v 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        p.mask i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        square i
    let square1 := index_mut_back i3
    ok (cont (iter1, square1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::open_key]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.open_key_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.Product)
  (v1 : alloc.vec.Vec Std.U32) (square : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, square1) => keygen.Party.open_key_loop.body v v1 iter1
      square1)
    (iter, square)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::open_key]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.open_key
  (self : keygen.Party) (other : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let (r, run_mut_back) ← keygen.Party.run_mut self
  match r with
  | core.result.Result.Ok run =>
    let b ← alloc.vec.Vec.is_empty Global run.vector
    if b
    then
      let self1 := run_mut_back r
      ok (core.result.Result.Err Abort.Order, self1)
    else
      let s := alloc.vec.Vec.deref run.vector
      let r1 ←
        keygen.key.accept_opening
          {
            me := self.me,
            pair := run.pair,
            kd0 := run.kd0,
            step := keygen.key.STEP_CUBES,
            view := run.v2
          } s other tags1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U32) val { «end» := keygen.key.VALUES }
        let r2 ← keygen.key.factors s1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U32) val { start := keygen.key.VALUES }
          let rho ← keygen.key.rho_of s2
          let square ←
            alloc.vec.from_elem core.clone.CloneU32 0#u32 keygen.key.VALUES
          let square1 ←
            keygen.Party.open_key_loop
              { start := 0#usize, «end» := keygen.key.VALUES } run.products
              run.o1 square
          let p ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              engine.Product) run.products 0#usize
          let s3 := alloc.vec.Vec.deref p.x
          let s4 := alloc.vec.Vec.deref square1
          let s5 ← keygen.key.key_from val1 s3 s4
          let s6 := alloc.vec.Vec.deref s5
          let t ← keygen.key.t_of rho s6
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) s5
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) square1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch t
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s7 := alloc.vec.Vec.deref val2
            ct.open_slice core.marker.CopyU32 s7
            let s8 := alloc.vec.Vec.deref val
            let a ← keygen.key.next_view run.v2 s8
            let s9 := alloc.vec.Vec.deref val2
            let tags2 ←
              keygen.key.open_tags run.pair self.me run.kd0 keygen.key.STEP_KEY
                a s9
            let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 val2
            let self1 :=
              run_mut_back (core.result.Result.Ok
                {
                  run
                    with
                    o3 := val,
                    v3 := a,
                    factors := (some val1),
                    rho,
                    t_vector := v
                })
            ok (core.result.Result.Ok (keygen.wire.Reply.Vector val2 tags2),
              self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.wire.Reply (core.convert.FromSame Abort) residual
            let self1 := run_mut_back r
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.wire.Reply (core.convert.FromSame Abort) residual
          let self1 := run_mut_back r
          ok (r3, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
        let self1 := run_mut_back r
        ok (r2, self1)
  | core.result.Result.Err _ =>
    let self1 := run_mut_back r
    ok (core.result.Result.Err Abort.Order, self1)

/-- [nunatak_stateless::keygen::ends_tag]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.ends_tag
  (pair : Array Std.U8 32#usize) (ctx : Array Std.U8 64#usize)
  (proofs : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize)
  (ends : Slice Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice ctx)
  let c1 ← bytes.Code.fixed c s
  let s1 ← lift (Array.to_slice proofs)
  let c2 ← bytes.Code.fixed c1 s1
  let i ← lift (UScalar.cast .U32 «from»)
  let c3 ← bytes.Code.number c2 i
  let i1 ← lift (UScalar.cast .U32 «to»)
  let code1 ← bytes.Code.number c3 i1
  let s2 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 101#u8, 110#u8, 100#u8, 115#u8 ]))
  let a ← keygen.key.values_digest ends
  let s3 ← lift (Array.to_slice a)
  let c4 ← bytes.Code.fixed code1 s3
  let s4 := alloc.vec.Vec.deref c4.bytes
  oracle.mac pair s2 s4

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::cubes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.cubes_loop.body
  (ends : Slice (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) (me : Std.Usize)
  (a : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a1 : Array Std.U8 64#usize) (d : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U32)) 4#usize)) (Array (Option (alloc.vec.Vec Std.U32))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let (i, _, _) ← Slice.index_usize ends k
    let (_, v, _) ← Slice.index_usize ends k
    let (_, _, t) ← Slice.index_usize ends k
    let o1 ← Array.index_usize a i
    match o1 with
    | none => ok (cont (iter1, all))
    | some key =>
      if i != me
      then
        let s := alloc.vec.Vec.deref v
        let a2 ← keygen.ends_tag key a1 d i me s
        let s1 ← lift (Array.to_slice a2)
        let s2 ← lift (Array.to_slice t)
        let b ← code.same s1 s2
        if b
        then
          let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
          massert (i < 4#usize)
          let (o2, index_mut_back) ← Array.index_mut_usize all i
          let all1 := index_mut_back o2
          let a3 ← Array.update all1 i (some v1)
          ok (cont (iter1, a3))
        else ok (cont (iter1, all))
      else ok (cont (iter1, all))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::cubes]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.cubes_loop
  (iter : core.ops.range.Range Std.Usize)
  (ends : Slice (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) (me : Std.Usize)
  (a : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a1 : Array Std.U8 64#usize) (d : Array Std.U8 64#usize)
  (all : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  := do
  loop
    (fun (iter1, all1) => keygen.Party.cubes_loop.body ends me a a1 d iter1
      all1)
    (iter, all)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::cubes]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.cubes
  (self : keygen.Party)
  (commits : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (ends : Slice (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let r ← keygen.Party.run_ref self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
    let s1 ← lift (Array.to_slice val.lambda)
    let i ← keygen.seeds.COMMITS
    let b ← keygen.seeds.enough self.ids self.purpose commits s s1 i
    if b
    then
      let (r1, run_mut_back) ← keygen.Party.run_mut self
      match r1 with
      | core.result.Result.Ok run =>
        let b1 ← alloc.vec.Vec.is_empty Global run.ends
        if b1
        then
          let self1 := run_mut_back r1
          ok (core.result.Result.Err Abort.Order, self1)
        else
          let s2 := alloc.vec.Vec.deref run.provers
          let s3 := alloc.vec.Vec.deref run.proofs
          let d ← engine.digest run.ctx s2 s3
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 run.ends
          massert (self.me < 4#usize)
          let (o, index_mut_back) ←
            Array.index_mut_usize
              (Array.make 4#usize [ none, none, none, none ]) self.me
          let all := index_mut_back o
          let a ← Array.update all self.me (some v)
          let i1 := Slice.len ends
          let all1 ←
            keygen.Party.cubes_loop { start := 0#usize, «end» := i1 } ends
              self.me run.pair run.ctx d a
          let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 run.o1
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 run.o2
          let s4 := alloc.vec.Vec.deref run.provers
          let s5 := alloc.vec.Vec.deref run.proofs
          let s6 := alloc.vec.Vec.deref run.windows
          let s7 ← lift (Array.to_slice (Array.make 2#usize [ v1, v2 ]))
          let r2 ← engine.check self.me s4 s5 all1 run.gamma s6 s7
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let p ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                engine.Product) run.products 1#usize
            let s8 := alloc.vec.Vec.deref run.o2
            let vector ← keygen.key.cube_vector run.seeds self.me run.v0 p s8
            let s9 := alloc.vec.Vec.deref vector
            ct.open_slice core.marker.CopyU32 s9
            let s10 := alloc.vec.Vec.deref vector
            let tags1 ←
              keygen.key.open_tags run.pair self.me run.kd0
                keygen.key.STEP_CUBES run.v2 s10
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 vector
            let v4 ←
              alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone
                run.list
            let b2 ←
              keygen.seeds.Bytes.Insts.CoreCloneClone.clone run.held.bytes
            let self1 :=
              run_mut_back (core.result.Result.Ok { run with vector := v3 })
            let b3 := core.option.Option.is_none self1.disk.committed
            if b3
            then
              ok (core.result.Result.Ok (keygen.wire.Reply.Vector vector
                tags1),
                {
                  self1
                    with
                    disk :=
                      {
                        self1.disk
                          with
                          committed :=
                            (some { list := v4, bytes := b2, commits })
                      }
                })
            else
              ok (core.result.Result.Ok (keygen.wire.Reply.Vector vector
                tags1), self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.wire.Reply (core.convert.FromSame Abort) residual
            let self1 := run_mut_back r1
            ok (r3, self1)
      | core.result.Result.Err _ =>
        let self1 := run_mut_back r1
        ok (core.result.Result.Err Abort.Order, self1)
    else ok (core.result.Result.Err Abort.Order, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Reply (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::sign_proof]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.sign_proof
  (self : keygen.Party) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let r ← keygen.Party.run_ref self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← core.option.Option.as_ref val.proof
    match o with
    | none => ok (core.result.Result.Err Abort.Order, self)
    | some p =>
      let c ← bytes.Code.new
      let s ← lift (Array.to_slice val.ctx)
      let c1 ← bytes.Code.fixed c s
      let v ← keygen.proof_bytes p
      let s1 := alloc.vec.Vec.deref v
      let c2 ← bytes.Code.string c1 s1
      let s2 := alloc.vec.Vec.deref self.sk
      let s3 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8 ]))
      let s4 := alloc.vec.Vec.deref c2.bytes
      let r1 ← keygen.seeds.sign s2 self.ids self.purpose self.me s3 s4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (keygen.wire.Reply.ProofSig val1), self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
        ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Reply (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::proof_tag]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.proof_tag
  (pair : Array Std.U8 32#usize) (ctx : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) (proof : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8 ]))
  let c ← bytes.Code.new
  let s1 ← lift (Array.to_slice ctx)
  let c1 ← bytes.Code.fixed c s1
  let i ← lift (UScalar.cast .U32 «from»)
  let c2 ← bytes.Code.number c1 i
  let i1 ← lift (UScalar.cast .U32 «to»)
  let c3 ← bytes.Code.number c2 i1
  let c4 ← bytes.Code.string c3 proof
  let s2 := alloc.vec.Vec.deref c4.bytes
  oracle.mac pair s s2

/-- [nunatak_stateless::keygen::unproved]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.unproved
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (me : Std.Usize) (run : keygen.Run)
  (shown : (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) :
  Result Bool
  := do
  let (h, p, a, o) := shown
  let bytes1 ← keygen.proof_bytes p
  let o1 ← Array.index_usize run.pair h
  let by_tag : Bool ←
    match o1 with
    | none => ok false
    | some key =>
      do
      let s := alloc.vec.Vec.deref bytes1
      let a1 ← keygen.proof_tag key run.ctx h me s
      let s1 ← lift (Array.to_slice a1)
      let s2 ← lift (Array.to_slice a)
      code.same s1 s2
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice run.ctx)
  let c1 ← bytes.Code.fixed c s
  let s1 := alloc.vec.Vec.deref bytes1
  let c2 ← bytes.Code.string c1 s1
  let by_sig : Bool ←
    match o with
    | none => ok false
    | some sig =>
      do
      let s2 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8 ]))
      let s3 := alloc.vec.Vec.deref c2.bytes
      let s4 := alloc.vec.Vec.deref sig
      keygen.seeds.signed ids purpose h s2 s3 s4
  if h != me
  then if by_tag
       then ok false
       else ok (¬ by_sig)
  else ok false

/-- [nunatak_stateless::keygen::in_place]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.in_place_loop.body
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (provers : Slice Std.Usize) (me : Std.Usize)
  (own : engine.Proof) (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let (h, _, _, _) ← Slice.index_usize proofs k
    let (_, p, _, _) ← Slice.index_usize proofs k
    let i ← Slice.index_usize provers k
    if h != i
    then ok (cont (iter1, false))
    else
      if h = me
      then
        let b ←
          core.cmp.impls.PartialEqShared.ne
            engine.Proof.Insts.CoreCmpPartialEqProof p own
        if b
        then ok (cont (iter1, false))
        else ok (cont (iter1, ok1))
      else ok (cont (iter1, ok1))

/-- [nunatak_stateless::keygen::in_place]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.in_place_loop
  (iter : core.ops.range.Range Std.Usize)
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (provers : Slice Std.Usize) (me : Std.Usize)
  (own : engine.Proof) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.in_place_loop.body proofs provers me own iter1
      ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::in_place]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.in_place
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (provers : Slice Std.Usize) (me : Std.Usize)
  (own : engine.Proof) :
  Result Bool
  := do
  let i := Slice.len proofs
  keygen.in_place_loop { start := 0#usize, «end» := i } proofs provers me own
    true

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::shown_proofs]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.shown_proofs_loop.body
  (self : keygen.Party) (a : Array (alloc.vec.Vec Std.U8) 4#usize)
  (a1 : Array Std.U8 64#usize)
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (v : alloc.vec.Vec keygen.seeds.Header)
  (a2 : Array Std.U8 64#usize) (h : keygen.seeds.Held)
  (a3 : Array Std.U8 64#usize) (a4 : Array (Array Std.U8 32#usize) 4#usize)
  (a5 : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a6 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec engine.Product)
  (v2 : alloc.vec.Vec Std.U32) (a7 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.U32) (a8 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec engine.Window) (a9 : Array Std.U8 64#usize)
  (f : extension.Fq16) (o : Option engine.Proof) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec engine.Proof) (v7 : alloc.vec.Vec Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (a10 : Array Std.U8 64#usize) (o1 : Option keygen.key.Factors)
  (a11 : Array Std.U8 32#usize) (v10 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec engine.Proof)
  (bad : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.Proof) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec engine.Proof) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (list, bad))
  | some k =>
    let t ← Slice.index_usize proofs k
    let b ←
      keygen.unproved a a1 self.me
        {
          list := v,
          lambda := a2,
          held := h,
          kd0 := a3,
          seeds := a4,
          pair := a5,
          v0 := a6,
          products := v1,
          o1 := v2,
          v1 := a7,
          o2 := v3,
          v2 := a8,
          windows := v4,
          ctx := a9,
          gamma := f,
          proof := o,
          provers := v5,
          proofs := v6,
          ends := v7,
          vector := v8,
          o3 := v9,
          v3 := a10,
          factors := o1,
          rho := a11,
          t_vector := v10
        } t
    let bad1 ←
      if b
      then
        do
        let (i, _, _, _) ← Slice.index_usize proofs k
        alloc.vec.Vec.push bad i
      else ok bad
    let (_, p, _, _) ← Slice.index_usize proofs k
    let p1 ← engine.Proof.Insts.CoreCloneClone.clone p
    let list1 ← alloc.vec.Vec.push list p1
    ok (cont (iter1, list1, bad1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::shown_proofs]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.shown_proofs_loop
  (self : keygen.Party) (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (v : alloc.vec.Vec keygen.seeds.Header)
  (a2 : Array Std.U8 64#usize) (h : keygen.seeds.Held)
  (a3 : Array Std.U8 64#usize) (a4 : Array (Array Std.U8 32#usize) 4#usize)
  (a5 : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a6 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec engine.Product)
  (v2 : alloc.vec.Vec Std.U32) (a7 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.U32) (a8 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec engine.Window) (a9 : Array Std.U8 64#usize)
  (f : extension.Fq16) (o : Option engine.Proof) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec engine.Proof) (v7 : alloc.vec.Vec Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (a10 : Array Std.U8 64#usize) (o1 : Option keygen.key.Factors)
  (a11 : Array Std.U8 32#usize) (v10 : alloc.vec.Vec Std.U32)
  (list : alloc.vec.Vec engine.Proof) (bad : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec engine.Proof) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, list1, bad1) => keygen.Party.shown_proofs_loop.body self a a1
      proofs v a2 h a3 a4 a5 a6 v1 v2 a7 v3 a8 v4 a9 f o v5 v6 v7 v8 v9 a10 o1
      a11 v10 iter1 list1 bad1)
    (iter, list, bad)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::shown_proofs]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.shown_proofs
  (self : keygen.Party)
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) :
  Result (core.result.Result ((alloc.vec.Vec engine.Proof) × (alloc.vec.Vec
    Std.Usize)) Abort)
  := do
  let r ← keygen.Party.run_ref self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← core.option.Option.as_ref val.proof
    match o with
    | none => ok (core.result.Result.Err Abort.Order)
    | some p =>
      let i := Slice.len proofs
      let i1 := alloc.vec.Vec.len val.provers
      if i != i1
      then ok (core.result.Result.Err Abort.Order)
      else
        let s := alloc.vec.Vec.deref val.provers
        let b ← keygen.in_place proofs s self.me p
        if b
        then
          let i2 := Slice.len proofs
          let list := alloc.vec.Vec.with_capacity engine.Proof i2
          let i3 := Slice.len proofs
          let (list1, bad) ←
            keygen.Party.shown_proofs_loop self
              { start := 0#usize, «end» := i3 } self.ids self.purpose proofs
              val.list val.lambda val.held val.kd0 val.seeds val.pair 
              val.v0 val.products val.o1 val.v1 val.o2 val.v2 val.windows
              val.ctx val.gamma val.proof val.provers val.proofs val.ends
              val.vector val.o3 val.v3 val.factors val.rho val.t_vector list
              (alloc.vec.Vec.new Std.Usize)
          ok (core.result.Result.Ok (list1, bad))
        else ok (core.result.Result.Err Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec engine.Proof) × (alloc.vec.Vec Std.Usize))
      (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::ends]: loop body 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.ends_loop0_loop0.body
  (me : Std.Usize) (a : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a1 : Array Std.U8 64#usize) (ends : alloc.vec.Vec Std.U32)
  (d : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize)) (Array (Array Std.U8 32#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags1)
  | some j =>
    let o1 ← Array.index_usize a j
    match o1 with
    | none => ok (cont (iter1, tags1))
    | some k =>
      if j != me
      then
        let s := alloc.vec.Vec.deref ends
        let a2 ← keygen.ends_tag k a1 d me j s
        let a3 ← Array.update tags1 j a2
        ok (cont (iter1, a3))
      else ok (cont (iter1, tags1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::ends]: loop 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.ends_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (a1 : Array Std.U8 64#usize) (ends : alloc.vec.Vec Std.U32)
  (d : Array Std.U8 64#usize) (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, tags2) => keygen.Party.ends_loop0_loop0.body me a a1 ends d
      iter1 tags2)
    (iter, tags1)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::ends]: loop body 2:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.ends_loop0_loop1.body
  (e : Array extension.Fq16 3#usize) (iter : core.ops.range.Range Std.Usize)
  (ends : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ends)
  | some x =>
    let f ← Array.index_usize e x
    let ends1 ← extension.Fq16.to_values f ends
    ok (cont (iter1, ends1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::ends]: loop 2:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.ends_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (ends : alloc.vec.Vec Std.U32)
  (e : Array extension.Fq16 3#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, ends1) => keygen.Party.ends_loop0_loop1.body e iter1 ends1)
    (iter, ends)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::ends]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.ends_loop0.body
  (run_mut_back : core.result.Result keygen.Run Abort → keygen.Party)
  (me : Std.Usize) (list : alloc.vec.Vec engine.Proof) (run : keygen.Run)
  (iter : core.ops.range.Range Std.Usize) (ends : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) ((core.result.Result keygen.wire.Reply Abort) × keygen.Party))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref run.provers
    let s1 := alloc.vec.Vec.deref list
    let d ← engine.digest run.ctx s s1
    let a := Array.repeat 32#usize 0#u8
    let tags1 := Array.repeat 4#usize a
    let tags2 ←
      keygen.Party.ends_loop0_loop0
        { start := 0#usize, «end» := params.PARTIES } me run.pair run.ctx ends
        d tags1
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 ends
    let self :=
      run_mut_back (core.result.Result.Ok
        { run with proofs := list, ends := v })
    ok (done (core.result.Result.Ok (keygen.wire.Reply.Ends ends tags2), self))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        run.provers k
    let s := alloc.vec.Vec.deref run.windows
    let s1 := alloc.vec.Vec.deref run.products
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice engine.Proof)
        list k
    let r ← engine.ends run.seeds me i run.ctx run.gamma s s1 p
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let ends1 ←
        keygen.Party.ends_loop0_loop1 { start := 0#usize, «end» := 3#usize }
          ends val
      ok (cont (iter1, ends1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
      let self := run_mut_back (core.result.Result.Ok run)
      ok (done (r1, self))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::ends]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.ends_loop0
  (run_mut_back : core.result.Result keygen.Run Abort → keygen.Party)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (list : alloc.vec.Vec engine.Proof) (run : keygen.Run)
  (ends : alloc.vec.Vec Std.U32) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  loop
    (fun (iter1, ends1) => keygen.Party.ends_loop0.body run_mut_back me list
      run iter1 ends1)
    (iter, ends)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::ends]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.ends
  (self : keygen.Party)
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let r ← keygen.Party.shown_proofs self proofs
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (list, bad) := val
    let b ← alloc.vec.Vec.is_empty Global bad
    if b
    then
      let (r1, run_mut_back) ← keygen.Party.run_mut self
      match r1 with
      | core.result.Result.Ok run =>
        let i := alloc.vec.Vec.len list
        let i1 ← 48#usize * i
        let ends := alloc.vec.Vec.with_capacity Std.U32 i1
        let i2 := alloc.vec.Vec.len list
        keygen.Party.ends_loop0 run_mut_back { start := 0#usize, «end» := i2 }
          self.me list run ends
      | core.result.Result.Err _ =>
        let self1 := run_mut_back r1
        ok (core.result.Result.Err Abort.Order, self1)
    else ok (core.result.Result.Ok (keygen.wire.Reply.Complain bad), self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Reply (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::forget_check]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.forget_check (run : keygen.Run) : Result keygen.Run := do
  ok
    {
      run
        with
        proof := none,
        provers := (alloc.vec.Vec.new Std.Usize),
        proofs := (alloc.vec.Vec.new engine.Proof),
        ends := (alloc.vec.Vec.new Std.U32),
        vector := (alloc.vec.Vec.new Std.U32),
        o3 := (alloc.vec.Vec.new Std.U32),
        factors := none,
        t_vector := (alloc.vec.Vec.new Std.U32)
    }

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::prove]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.prove_loop.body
  (me : Std.Usize) (a : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (ctx : Array Std.U8 64#usize) (bytes1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize)) (Array (Array Std.U8 32#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags1)
  | some j =>
    let o1 ← Array.index_usize a j
    match o1 with
    | none => ok (cont (iter1, tags1))
    | some k =>
      if j != me
      then
        let s := alloc.vec.Vec.deref bytes1
        let a1 ← keygen.proof_tag k ctx me j s
        let a2 ← Array.update tags1 j a1
        ok (cont (iter1, a2))
      else ok (cont (iter1, tags1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::prove]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.prove_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (ctx : Array Std.U8 64#usize) (tags1 : Array (Array Std.U8 32#usize) 4#usize)
  (bytes1 : alloc.vec.Vec Std.U8) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, tags2) => keygen.Party.prove_loop.body me a ctx bytes1 iter1
      tags2)
    (iter, tags1)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::prove]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.prove
  (self : keygen.Party) (opened : alloc.vec.Vec Std.U32)
  (windows : alloc.vec.Vec engine.Window) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let i := alloc.vec.Vec.len opened
  if i != keygen.key.VALUES
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let s := alloc.vec.Vec.deref windows
    let a := Array.repeat 2#usize keygen.key.VALUES
    let s1 ← lift (Array.to_slice a)
    let b ← engine.covers s s1
    if b
    then
      let (r, run_mut_back) ← keygen.Party.run_mut self
      match r with
      | core.result.Result.Ok run =>
        let i1 := alloc.vec.Vec.len run.products
        if i1 < 2#usize
        then
          let self1 := run_mut_back r
          ok (core.result.Result.Err Abort.Order, self1)
        else
          let b1 ←
            alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 
              run.o2 opened
          let run1 ← if b1
                     then keygen.forget_check run
                     else ok run
          let s2 := alloc.vec.Vec.deref opened
          let a1 ← keygen.key.next_view run1.v1 s2
          let s3 := alloc.vec.Vec.deref windows
          let (ctx, gamma) ← engine.gamma a1 s3
          let s4 := alloc.vec.Vec.deref windows
          let s5 := alloc.vec.Vec.deref run1.products
          let proof ← engine.prove run1.seeds self.me ctx gamma s4 s5
          let a2 := Array.repeat 32#usize 0#u8
          let tags1 := Array.repeat 4#usize a2
          let bytes1 ← keygen.proof_bytes proof
          let tags2 ←
            keygen.Party.prove_loop
              { start := 0#usize, «end» := params.PARTIES } self.me run1.pair
              ctx tags1 bytes1
          let p ← engine.Proof.Insts.CoreCloneClone.clone proof
          let s6 := alloc.vec.Vec.deref windows
          let v ← keygen.provers_of s6
          let self1 :=
            run_mut_back (core.result.Result.Ok
              {
                run1
                  with
                  o2 := opened,
                  v2 := a1,
                  windows,
                  ctx,
                  gamma,
                  proof := (some p),
                  provers := v,
                  proofs := (alloc.vec.Vec.new engine.Proof),
                  ends := (alloc.vec.Vec.new Std.U32)
              })
          ok (core.result.Result.Ok (keygen.wire.Reply.Proof proof tags2),
            self1)
      | core.result.Result.Err _ =>
        let self1 := run_mut_back r
        ok (core.result.Result.Err Abort.Order, self1)
    else ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak_stateless::keygen::windows_fit]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.windows_fit_loop.body
  (windows : Slice engine.Window) (segment : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let w ← Slice.index_usize windows k
    if ok1
    then
      if w.segment = segment
      then
        if w.lo < w.hi
        then
          if w.hi <= keygen.key.VALUES
          then
            if k = 0#usize
            then
              let i ← Array.index_usize w.parties 0#usize
              if i < params.PARTIES
              then
                let i1 ← Array.index_usize w.parties 1#usize
                if i1 < params.PARTIES
                then
                  let i2 ← Array.index_usize w.parties 2#usize
                  if i2 < params.PARTIES
                  then
                    let i3 ← Array.index_usize w.parties 0#usize
                    let i4 ← Array.index_usize w.parties 1#usize
                    if i3 != i4
                    then
                      let i5 ← Array.index_usize w.parties 0#usize
                      let i6 ← Array.index_usize w.parties 2#usize
                      if i5 != i6
                      then
                        let i7 ← Array.index_usize w.parties 1#usize
                        let i8 ← Array.index_usize w.parties 2#usize
                        ok (cont (iter1, i7 != i8))
                      else ok (cont (iter1, false))
                    else ok (cont (iter1, false))
                  else ok (cont (iter1, false))
                else ok (cont (iter1, false))
              else ok (cont (iter1, false))
            else
              let i ← k - 1#usize
              let w1 ← Slice.index_usize windows i
              if w1.hi <= w.lo
              then
                let i1 ← Array.index_usize w.parties 0#usize
                if i1 < params.PARTIES
                then
                  let i2 ← Array.index_usize w.parties 1#usize
                  if i2 < params.PARTIES
                  then
                    let i3 ← Array.index_usize w.parties 2#usize
                    if i3 < params.PARTIES
                    then
                      let i4 ← Array.index_usize w.parties 0#usize
                      let i5 ← Array.index_usize w.parties 1#usize
                      if i4 != i5
                      then
                        let i6 ← Array.index_usize w.parties 0#usize
                        let i7 ← Array.index_usize w.parties 2#usize
                        if i6 != i7
                        then
                          let i8 ← Array.index_usize w.parties 1#usize
                          let i9 ← Array.index_usize w.parties 2#usize
                          ok (cont (iter1, i8 != i9))
                        else ok (cont (iter1, false))
                      else ok (cont (iter1, false))
                    else ok (cont (iter1, false))
                  else ok (cont (iter1, false))
                else ok (cont (iter1, false))
              else ok (cont (iter1, false))
          else ok (cont (iter1, false))
        else ok (cont (iter1, false))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::windows_fit]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.windows_fit_loop
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (segment : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.windows_fit_loop.body windows segment iter1
      ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::windows_fit]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.windows_fit
  (windows : Slice engine.Window) (segment : Std.Usize) : Result Bool := do
  let i := Slice.len windows
  keygen.windows_fit_loop { start := 0#usize, «end» := i } windows segment true

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::banned]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.banned (self : keygen.Party) : Result Bool := do
  if self.disk.lost
  then ok (core.option.Option.is_none self.disk.last)
  else
    if self.disk.draw > 0#u8
    then ok (core.option.Option.is_none self.disk.last)
    else ok false

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::commit]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.commit
  (self : keygen.Party) (certificate : Option keygen.seeds.Certificate)
  (opened : alloc.vec.Vec Std.U32) (windows : Slice engine.Window) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let r ← keygen.Party.run_ref self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (self1, holds) ←
      match certificate with
      | none => ok (self, true)
      | some c =>
        do
        let s := alloc.vec.Vec.deref self.disk.named
        let holds1 ←
          keygen.seeds.Certificate.valid c self.ids self.purpose s val.lambda
        ok (self, holds1)
    let b ← keygen.Party.banned self1
    if b
    then ok (core.result.Result.Err Abort.Order, self1)
    else
      if holds
      then
        let i := alloc.vec.Vec.len opened
        if i != keygen.key.VALUES
        then ok (core.result.Result.Err Abort.Malformed, self1)
        else
          let b1 ← keygen.windows_fit windows 1#usize
          if b1
          then
            let i1 := alloc.vec.Vec.len val.products
            let moved : Bool ←
              if i1 < 2#usize
              then ok true
              else
                alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32
                  val.o1 opened
            let self2 ←
              match certificate with
              | none => ok self1
              | some c =>
                do
                let b2 := core.option.Option.is_none self1.disk.marked
                let o ←
                  if b2
                  then
                    do
                    let v ←
                      alloc.vec.CloneVec.clone
                        keygen.seeds.Header.Insts.CoreCloneClone val.list
                    let b3 ←
                      keygen.seeds.Bytes.Insts.CoreCloneClone.clone
                        val.held.bytes
                    ok (some ({ list := v, bytes := b3, certificate := c } :
                      keygen.disk.Marked))
                  else ok self1.disk.marked
                ok { self1 with disk := { self1.disk with marked := o } }
            let (r1, run_mut_back) ← keygen.Party.run_mut self2
            match r1 with
            | core.result.Result.Ok run =>
              let run1 ←
                if moved
                then
                  do
                  let s := alloc.vec.Vec.deref opened
                  let a ← keygen.key.next_view run.v0 s
                  let p ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      engine.Product) run.products 0#usize
                  let s1 := alloc.vec.Vec.deref opened
                  let cubes ← keygen.key.cubes run.seeds self2.me a p s1
                  let v ← alloc.vec.Vec.truncate Global run.products 1#usize
                  let v1 ← alloc.vec.Vec.push v cubes
                  keygen.forget_check
                    { run with products := v1, o1 := opened, v1 := a }
                else ok run
              let p ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  engine.Product) run1.products 1#usize
              let r2 ← keygen.window_points p self2.me windows 1#usize
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let self3 := run_mut_back (core.result.Result.Ok run1)
                let o ← keygen.disk.Disk.mark self3.disk
                let signs ←
                  core.option.Option.Insts.CoreCmpPartialEqOption.eq
                    (Array.Insts.CoreCmpPartialEqArray 64#usize
                    core.cmp.PartialEqU8) o (some val.lambda)
                if signs
                then
                  let s := alloc.vec.Vec.deref self3.sk
                  let s1 ←
                    lift (Array.to_slice
                      (Array.make 6#usize [
                        99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
                        ]))
                  let s2 ← lift (Array.to_slice val.lambda)
                  let r3 ←
                    keygen.seeds.sign s self3.ids self3.purpose self2.me s1 s2
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    ok (core.result.Result.Ok (keygen.wire.Reply.Commit (some
                      val2) val1), self3)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        keygen.wire.Reply (core.convert.FromSame Abort)
                        residual
                    ok (r4, self3)
                else
                  ok (core.result.Result.Ok (keygen.wire.Reply.Commit none
                    val1), self3)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.wire.Reply (core.convert.FromSame Abort) residual
                let self3 := run_mut_back (core.result.Result.Ok run1)
                ok (r3, self3)
            | core.result.Result.Err _ =>
              let self3 := run_mut_back r1
              ok (core.result.Result.Err Abort.Order, self3)
          else ok (core.result.Result.Err Abort.Malformed, self1)
      else ok (core.result.Result.Err Abort.Order, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Reply (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::serve]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.serve_loop.body
  (d : Array Std.U8 64#usize) (list : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (known : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done known)
  | some k =>
    if known
    then ok (cont (iter1, true))
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) list k
      let known1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a d
      ok (cont (iter1, known1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::serve]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.serve_loop
  (iter : core.ops.range.Range Std.Usize) (d : Array Std.U8 64#usize)
  (list : alloc.vec.Vec (Array Std.U8 64#usize)) (known : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, known1) => keygen.Party.serve_loop.body d list iter1 known1)
    (iter, known)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::serve]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.serve
  (self : keygen.Party) (h : keygen.seeds.Hello) :
  Result (Bool × keygen.Party)
  := do
  let d ← keygen.seeds.Hello.digest h
  let (list, index_mut_back) ← Array.index_mut_usize self.served h.from
  let i := alloc.vec.Vec.len list
  let known ←
    keygen.Party.serve_loop { start := 0#usize, «end» := i } d list false
  if known
  then let a := index_mut_back list
       ok (true, { self with served := a })
  else
    let i1 := alloc.vec.Vec.len list
    let i2 ← lift (UScalar.cast .Usize params.DRAWS)
    if i1 >= i2
    then let a := index_mut_back list
         ok (false, { self with served := a })
    else
      let list1 ← alloc.vec.Vec.push list d
      let a := index_mut_back list1
      ok (true, { self with served := a })

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::forward]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.forward
  (self : keygen.Party) (list : alloc.vec.Vec keygen.seeds.Header)
  (hello : keygen.seeds.Hello) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let b ← keygen.seeds.list_valid self.ids self.purpose list
  if b
  then
    let b1 ← keygen.seeds.Hello.valid hello self.ids self.purpose
    if b1
    then
      let a ← keygen.seeds.list_digest self.purpose list
      let b2 ← keygen.Party.elsewhere self a
      if b2
      then let r ← keygen.Party.marks self
           ok (core.result.Result.Ok r, self)
      else
        let prior ← keygen.Party.prior_bytes self
        let (o, prior1) ←
          match self.run with
          | none => ok (none, prior)
          | some run =>
            do
            let b3 ←
              keygen.seeds.Bytes.Insts.CoreCloneClone.clone run.held.bytes
            let prior2 ← alloc.vec.Vec.push prior b3
            ok (self.run, prior2)
        let s ←
          lift (Array.to_slice
            (Std.Array.empty (keygen.seeds.Header × keygen.seeds.Item)))
        let s1 ← lift (Array.to_slice (Std.Array.empty keygen.seeds.Forward))
        let found ← keygen.Party.gather { self with run := o } list s s1 prior1
        let b3 ← keygen.seeds.Gathered.ready found
        if b3
        then
          if hello.from = self.me
          then ok (core.result.Result.Err Abort.Order, { self with run := o })
          else
            let (b4, self1) ← keygen.Party.serve { self with run := o } hello
            if b4
            then
              let s2 := alloc.vec.Vec.deref self1.sk
              let r ←
                keygen.seeds.make_forward self1.me self1.disk.sigma s2
                  self1.ids self1.purpose list found.held.bytes hello
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | none => ok (core.result.Result.Err Abort.Order, self1)
                | some f =>
                  ok (core.result.Result.Ok (keygen.wire.Reply.Forward f),
                    self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.wire.Reply (core.convert.FromSame Abort) residual
                ok (r1, self1)
            else ok (core.result.Result.Err Abort.Order, self1)
        else ok (core.result.Result.Err Abort.Order, { self with run := o })
    else ok (core.result.Result.Err Abort.Order, self)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::take_list]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.take_list
  (self : keygen.Party) (list : alloc.vec.Vec keygen.seeds.Header)
  (held : keygen.seeds.Held) :
  Result keygen.Party
  := do
  let o ← core.option.Option.as_ref self.run
  match o with
  | none =>
    let kd0 ← keygen.seeds.first_digest self.purpose held.list
    let pair ←
      keygen.seeds.pair_keys kd0 self.me self.disk.sigma self.disk.parts
    let seeds ← keygen.seeds.set_seeds kd0 list self.me held.bytes
    let v0 ← keygen.key.first_view kd0 0#u32
    let first ← keygen.key.squares seeds self.me v0
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ first ] : Array
        engine.Product 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let a := Array.repeat 64#usize 0#u8
    let a1 := Array.repeat 64#usize 0#u8
    let a2 := Array.repeat 64#usize 0#u8
    let a3 := Array.repeat 64#usize 0#u8
    let a4 := Array.repeat 32#usize 0#u8
    ok
      {
        self
          with
          run :=
            (some
              {
                list,
                lambda := held.list,
                held,
                kd0,
                seeds,
                pair,
                v0,
                products := ret,
                o1 := (alloc.vec.Vec.new Std.U32),
                v1 := a,
                o2 := (alloc.vec.Vec.new Std.U32),
                v2 := a1,
                windows := (alloc.vec.Vec.new engine.Window),
                ctx := a2,
                gamma := extension.Fq16.ZERO,
                proof := none,
                provers := (alloc.vec.Vec.new Std.Usize),
                proofs := (alloc.vec.Vec.new engine.Proof),
                ends := (alloc.vec.Vec.new Std.U32),
                vector := (alloc.vec.Vec.new Std.U32),
                o3 := (alloc.vec.Vec.new Std.U32),
                v3 := a3,
                factors := none,
                rho := a4,
                t_vector := (alloc.vec.Vec.new Std.U32)
              })
      }
  | some run =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 run.lambda
        held.list
    if b
    then ok self
    else
      let kd0 ← keygen.seeds.first_digest self.purpose held.list
      let pair ←
        keygen.seeds.pair_keys kd0 self.me self.disk.sigma self.disk.parts
      let seeds ← keygen.seeds.set_seeds kd0 list self.me held.bytes
      let v0 ← keygen.key.first_view kd0 0#u32
      let first ← keygen.key.squares seeds self.me v0
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ first ] : Array
          engine.Product 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let a := Array.repeat 64#usize 0#u8
      let a1 := Array.repeat 64#usize 0#u8
      let a2 := Array.repeat 64#usize 0#u8
      let a3 := Array.repeat 64#usize 0#u8
      let a4 := Array.repeat 32#usize 0#u8
      ok
        {
          self
            with
            run :=
              (some
                {
                  list,
                  lambda := held.list,
                  held,
                  kd0,
                  seeds,
                  pair,
                  v0,
                  products := ret,
                  o1 := (alloc.vec.Vec.new Std.U32),
                  v1 := a,
                  o2 := (alloc.vec.Vec.new Std.U32),
                  v2 := a1,
                  windows := (alloc.vec.Vec.new engine.Window),
                  ctx := a2,
                  gamma := extension.Fq16.ZERO,
                  proof := none,
                  provers := (alloc.vec.Vec.new Std.Usize),
                  proofs := (alloc.vec.Vec.new engine.Proof),
                  ends := (alloc.vec.Vec.new Std.U32),
                  vector := (alloc.vec.Vec.new Std.U32),
                  o3 := (alloc.vec.Vec.new Std.U32),
                  v3 := a3,
                  factors := none,
                  rho := a4,
                  t_vector := (alloc.vec.Vec.new Std.U32)
                })
        }

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::accept]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.accept
  (self : keygen.Party) (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (fwds : Slice keygen.seeds.Forward) (windows : Slice engine.Window) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let b ← keygen.seeds.list_valid self.ids self.purpose list
  if b
  then
    let b1 ← keygen.windows_fit windows 0#usize
    if b1
    then
      let a ← keygen.seeds.list_digest self.purpose list
      let b2 ← keygen.Party.elsewhere self a
      if b2
      then let r ← keygen.Party.marks self
           ok (core.result.Result.Ok r, self)
      else
        let v ← keygen.Party.prior_bytes self
        let found ← keygen.Party.gather self list deals fwds v
        let b3 ← keygen.seeds.Gathered.ready found
        if b3
        then
          let b4 ← keygen.Party.banned self
          if b4
          then ok (core.result.Result.Err Abort.Order, self)
          else
            let (r, self1) ← keygen.Party.keep self found
            match r with
            | core.result.Result.Ok h =>
              let self2 ← keygen.Party.take_list self1 list h
              let r1 ← keygen.Party.run_ref self2
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let p ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    engine.Product) val.products 0#usize
                let r2 ← keygen.window_points p self2.me windows 0#usize
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let s := alloc.vec.Vec.deref self2.sk
                  let s1 ←
                    lift (Array.to_slice
                      (Array.make 6#usize [
                        97#u8, 99#u8, 99#u8, 101#u8, 112#u8, 116#u8
                        ]))
                  let s2 ← lift (Array.to_slice val.lambda)
                  let r3 ←
                    keygen.seeds.sign s self2.ids self2.purpose self2.me s1 s2
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    ok (core.result.Result.Ok (keygen.wire.Reply.Accept val2
                      val1), self2)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        keygen.wire.Reply (core.convert.FromSame Abort)
                        residual
                    ok (r4, self2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      keygen.wire.Reply (core.convert.FromSame Abort) residual
                  ok (r3, self2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.wire.Reply (core.convert.FromSame Abort) residual
                ok (r2, self2)
            | core.result.Result.Err reply =>
              ok (core.result.Result.Ok reply, self1)
        else
          let (r, self1) ← keygen.Party.keep self found
          match r with
          | core.result.Result.Ok h =>
            let self2 ← keygen.Party.take_list self1 list h
            let r1 ← keygen.Party.run_ref self2
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let p ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  engine.Product) val.products 0#usize
              let r2 ← keygen.window_points p self2.me windows 0#usize
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let s := alloc.vec.Vec.deref self2.sk
                let s1 ←
                  lift (Array.to_slice
                    (Array.make 6#usize [
                      97#u8, 99#u8, 99#u8, 101#u8, 112#u8, 116#u8
                      ]))
                let s2 ← lift (Array.to_slice val.lambda)
                let r3 ←
                  keygen.seeds.sign s self2.ids self2.purpose self2.me s1 s2
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  ok (core.result.Result.Ok (keygen.wire.Reply.Accept val2
                    val1), self2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      keygen.wire.Reply (core.convert.FromSame Abort) residual
                  ok (r4, self2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.wire.Reply (core.convert.FromSame Abort) residual
                ok (r3, self2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.wire.Reply (core.convert.FromSame Abort) residual
              ok (r2, self2)
          | core.result.Result.Err reply =>
            ok (core.result.Result.Ok reply, self1)
    else ok (core.result.Result.Err Abort.Malformed, self)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::deal]: loop body 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.deal_loop0_loop0.body
  (hellos : Slice keygen.seeds.Hello) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.Party) (chosen : alloc.vec.Vec keygen.seeds.Hello) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Party ×
    (alloc.vec.Vec keygen.seeds.Hello)) (keygen.Party × (alloc.vec.Vec
    keygen.seeds.Hello)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, chosen))
  | some k =>
    let h ← Slice.index_usize hellos k
    if h.from != self.me
    then
      let b ← keygen.seeds.Hello.valid h self.ids self.purpose
      if b
      then
        let (b1, self1) ← keygen.Party.serve self h
        if b1
        then
          let h1 ← keygen.seeds.Hello.Insts.CoreCloneClone.clone h
          let chosen1 ← alloc.vec.Vec.push chosen h1
          ok (cont (iter1, self1, chosen1))
        else ok (cont (iter1, self1, chosen))
      else ok (cont (iter1, self, chosen))
    else ok (cont (iter1, self, chosen))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::deal]: loop 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.deal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Party)
  (hellos : Slice keygen.seeds.Hello)
  (chosen : alloc.vec.Vec keygen.seeds.Hello) :
  Result (keygen.Party × (alloc.vec.Vec keygen.seeds.Hello))
  := do
  loop
    (fun (iter1, self1, chosen1) => keygen.Party.deal_loop0_loop0.body hellos
      iter1 self1 chosen1)
    (iter, self, chosen)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::deal]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.deal_loop0.body
  (self : keygen.Party) (hellos : Slice keygen.seeds.Hello)
  (iter : core.ops.range.Range Std.Usize) (seen : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 4#usize))
    ((core.result.Result keygen.seeds.Dealing Abort) × keygen.Party))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := Slice.len hellos
    let (self1, chosen) ←
      keygen.Party.deal_loop0_loop0 { start := 0#usize, «end» := i } self
        hellos (alloc.vec.Vec.new keygen.seeds.Hello)
    let s := alloc.vec.Vec.deref self1.sk
    let s1 := alloc.vec.Vec.deref chosen
    let r ←
      keygen.seeds.Dealing.make self1.me self1.disk.draw self1.disk.sigma s
        self1.ids self1.purpose s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (done (core.result.Result.Ok val, self1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Dealing (core.convert.FromSame Abort) residual
      ok (done (r1, self1))
  | some k =>
    let h ← Slice.index_usize hellos k
    let b ← Array.index_usize seen h.from
    if b
    then ok (done (core.result.Result.Err Abort.Order, self))
    else
      let h1 ← Slice.index_usize hellos k
      let a ← Array.update seen h1.from true
      ok (cont (iter1, a))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::deal]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Party)
  (hellos : Slice keygen.seeds.Hello) (seen : Array Bool 4#usize) :
  Result ((core.result.Result keygen.seeds.Dealing Abort) × keygen.Party)
  := do
  loop
    (fun (iter1, seen1) => keygen.Party.deal_loop0.body self hellos iter1
      seen1)
    (iter, seen)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::deal]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.deal
  (self : keygen.Party) (hellos : Slice keygen.seeds.Hello) :
  Result ((core.result.Result keygen.seeds.Dealing Abort) × keygen.Party)
  := do
  let seen := Array.repeat 4#usize false
  let i := Slice.len hellos
  keygen.Party.deal_loop0 { start := 0#usize, «end» := i } self hellos seen

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::step]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.step
  (self : keygen.Party) (req : keygen.wire.Request) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  match req with
  | keygen.wire.Request.Start =>
    let s := alloc.vec.Vec.deref self.sk
    let r ←
      keygen.seeds.Hello.make self.me self.disk.draw self.disk.sigma s 
        self.ids self.purpose
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (keygen.wire.Reply.Hello val), self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
      ok (r1, self)
  | keygen.wire.Request.Hellos h =>
    let s := alloc.vec.Vec.deref h
    let (r, self1) ← keygen.Party.deal self s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (keygen.wire.Reply.Deal val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | keygen.wire.Request.List list deals forwards windows =>
    let s := alloc.vec.Vec.deref deals
    let s1 := alloc.vec.Vec.deref forwards
    let s2 := alloc.vec.Vec.deref windows
    keygen.Party.accept self list s s1 s2
  | keygen.wire.Request.Forward list hello =>
    keygen.Party.forward self list hello
  | keygen.wire.Request.Commit certificate opened windows =>
    let s := alloc.vec.Vec.deref windows
    keygen.Party.commit self certificate opened s
  | keygen.wire.Request.Prove opened windows =>
    keygen.Party.prove self opened windows
  | keygen.wire.Request.Ends proofs =>
    let s := alloc.vec.Vec.deref proofs
    keygen.Party.ends self s
  | keygen.wire.Request.SignProof => keygen.Party.sign_proof self
  | keygen.wire.Request.Cubes commits ends =>
    let s := alloc.vec.Vec.deref ends
    keygen.Party.cubes self commits s
  | keygen.wire.Request.Key vector tags1 =>
    keygen.Party.open_key self vector tags1
  | keygen.wire.Request.Final vector tags1 =>
    keygen.Party.finals self vector tags1
  | keygen.wire.Request.Tags «to» about =>
    keygen.Party.tags_in_full self «to» about
  | keygen.wire.Request.Repair list deals forwards replies finals commits =>
    let s := alloc.vec.Vec.deref deals
    let s1 := alloc.vec.Vec.deref forwards
    keygen.Party.repair self list s s1 replies finals commits
  | keygen.wire.Request.PairWith header item =>
    keygen.Party.pair_with self header item
  | keygen.wire.Request.Marks =>
    let r ← keygen.Party.marks self
    ok (core.result.Result.Ok r, self)
  | keygen.wire.Request.At _ _ =>
    ok (core.result.Result.Err Abort.Malformed, self)
  | keygen.wire.Request.Whole _ =>
    ok (core.result.Result.Err Abort.Malformed, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::whole]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.Party.whole_loop.body
  (iter : alloc.vec.into_iter.IntoIter keygen.wire.Request)
  (self : keygen.Party) (reply : core.result.Result keygen.wire.Reply Abort) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter keygen.wire.Request) ×
    keygen.Party × (core.result.Result keygen.wire.Reply Abort))
    ((core.result.Result keygen.wire.Reply Abort) × keygen.Party))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done (reply, self))
  | some step =>
    let (r, self1) ← keygen.Party.step self step
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← keygen.goes_on val
      if b
      then ok (cont (iter1, self1, core.result.Result.Ok val))
      else ok (done (core.result.Result.Ok val, self1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let reply1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
      ok (done (reply1, self1))

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::whole]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.Party.whole_loop
  (iter : alloc.vec.into_iter.IntoIter keygen.wire.Request)
  (self : keygen.Party) (reply : core.result.Result keygen.wire.Reply Abort) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  loop
    (fun (iter1, self1, reply1) => keygen.Party.whole_loop.body iter1 self1
      reply1)
    (iter, self, reply)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::whole]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.whole
  (self : keygen.Party) (steps : alloc.vec.Vec keygen.wire.Request) :
  Result ((core.result.Result keygen.wire.Reply Abort) × keygen.Party)
  := do
  let iter ← alloc.vec.IntoIteratorVec.into_iter steps
  keygen.Party.whole_loop iter self (core.result.Result.Err Abort.Malformed)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::answer]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.answer
  (self : keygen.Party) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.Party)
  := do
  let r ← keygen.wire.Request.decode request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | keygen.wire.Request.Start =>
      let (r1, self1) ← keygen.Party.step self keygen.wire.Request.Start
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Hellos _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.List _ _ _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Forward _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Commit _ _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Prove _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Ends _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.SignProof =>
      let (r1, self1) ← keygen.Party.step self keygen.wire.Request.SignProof
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Cubes _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Key _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Final _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Tags _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Repair _ _ _ _ _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.PairWith _ _ =>
      let (r1, self1) ← keygen.Party.step self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.Marks =>
      let (r1, self1) ← keygen.Party.step self keygen.wire.Request.Marks
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | keygen.wire.Request.At «at» request1 =>
      let r1 ← keygen.Party.on_view self request1 «at»
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, self1) ← keygen.Party.step self request1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a ← keygen.wire.answers self1.purpose self1.me request
          let v ← keygen.wire.Reply.named val1 a
          ok (core.result.Result.Ok v, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r3, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self)
    | keygen.wire.Request.Whole steps =>
      let (r1, self1) ← keygen.Party.whole self steps
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← keygen.wire.answers self1.purpose self1.me request
        let v ← keygen.wire.Reply.named val1 a
        ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::absent]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.absent_loop.body
  (me : Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize) (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    if w != me
    then
      let g ← keys.givers me w
      if out
      then ok (cont (iter1, true))
      else
        let i ← Array.index_usize g 0#usize
        let a ← Array.index_usize tags1 w
        let v ← Array.index_usize a i
        let b ← alloc.vec.Vec.is_empty Global v
        if b
        then ok (cont (iter1, true))
        else
          let i1 ← Array.index_usize g 1#usize
          let a1 ← Array.index_usize tags1 w
          let v1 ← Array.index_usize a1 i1
          let out1 ← alloc.vec.Vec.is_empty Global v1
          ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::absent]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.absent_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => keygen.absent_loop.body me tags1 iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::absent]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.absent
  (me : Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize) :
  Result Bool
  := do
  keygen.absent_loop { start := 0#usize, «end» := params.PARTIES } me tags1
    false

/-- [nunatak_stateless::keygen::take_hash]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.take_hash
  (me : Std.Usize) (w : Std.Usize) (givers : Array Std.Usize 2#usize)
  (kd : Array Std.U8 64#usize) (pair : Option (Array Std.U8 32#usize))
  (x : keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  let giver ← Array.index_usize givers 0#usize
  let other ← Array.index_usize givers 1#usize
  let a ← Array.index_usize sums w
  let sum ← Array.index_usize a other
  match pair with
  | none => ok (tags1, sums)
  | some p =>
    match sum with
    | none => ok (tags1, sums)
    | some s =>
      if x.from = giver
      then
        if x.about = w
        then
          if x.full
          then ok (tags1, sums)
          else
            let a1 ← Array.index_usize tags1 w
            let v ← Array.index_usize a1 giver
            let b ← alloc.vec.Vec.is_empty Global v
            if b
            then
              let o ← keygen.key.open_given p kd me x
              match o with
              | none => ok (tags1, sums)
              | some body =>
                let s1 := alloc.vec.Vec.deref body
                let s2 ← lift (Array.to_slice s)
                let b1 ← code.same s1 s2
                if b1
                then
                  let a2 ← Array.index_usize tags1 w
                  let v1 ← Array.index_usize a2 other
                  let set ←
                    alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
                      core.clone.CloneU32) v1
                  let _ ← Array.index_usize tags1 w
                  massert (giver < 4#usize)
                  let (a3, index_mut_back) ← Array.index_mut_usize tags1 w
                  let (v2, index_mut_back1) ← Array.index_mut_usize a3 giver
                  let a4 := index_mut_back1 v2
                  let tags2 := index_mut_back a4
                  let (a5, index_mut_back2) ← Array.index_mut_usize tags2 w
                  let a6 ← Array.update a5 giver set
                  let (a7, index_mut_back3) ← Array.index_mut_usize sums w
                  let a8 ← Array.update a7 giver sum
                  let _ ←
                    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)
                      body
                  let tags3 := index_mut_back2 a6
                  let sums1 := index_mut_back3 a8
                  ok (tags3, sums1)
                else
                  let _ ←
                    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)
                      body
                  ok (tags1, sums)
            else ok (tags1, sums)
        else ok (tags1, sums)
      else ok (tags1, sums)

/-- [nunatak_stateless::keygen::take_set]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.take_set
  (me : Std.Usize) (w : Std.Usize) (giver : Std.Usize)
  (kd : Array Std.U8 64#usize) (pair : Option (Array Std.U8 32#usize))
  (x : keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  match pair with
  | none => ok (tags1, sums)
  | some p =>
    if x.from = giver
    then
      if x.about = w
      then
        if x.full
        then
          let a ← Array.index_usize tags1 w
          let v ← Array.index_usize a giver
          let b ← alloc.vec.Vec.is_empty Global v
          if b
          then
            let o ← keygen.key.open_given p kd me x
            match o with
            | none => ok (tags1, sums)
            | some body =>
              let s := alloc.vec.Vec.deref body
              let o1 ← keygen.key.read_key_tags s
              match o1 with
              | none =>
                let _ ←
                  alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)
                    body
                ok (tags1, sums)
              | some set =>
                let s1 := alloc.vec.Vec.deref body
                let a1 ← keygen.key.tags_digest kd me w s1
                let (a2, index_mut_back) ← Array.index_mut_usize sums w
                let a3 ← Array.update a2 giver (some a1)
                let _ ← Array.index_usize tags1 w
                massert (giver < 4#usize)
                let (a4, index_mut_back1) ← Array.index_mut_usize tags1 w
                let (v1, index_mut_back2) ← Array.index_mut_usize a4 giver
                let a5 := index_mut_back2 v1
                let tags2 := index_mut_back1 a5
                let (a6, index_mut_back3) ← Array.index_mut_usize tags2 w
                let a7 ← Array.update a6 giver set
                let _ ←
                  alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)
                    body
                let tags3 := index_mut_back3 a7
                let sums1 := index_mut_back a3
                ok (tags3, sums1)
          else ok (tags1, sums)
        else ok (tags1, sums)
      else ok (tags1, sums)
    else ok (tags1, sums)

/-- [nunatak_stateless::keygen::take_tags]: loop body 2:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop0_loop0.body
  (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given) (w : Std.Usize)
  (g : Array Std.Usize 2#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)) ((Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags1, sums))
  | some e =>
    let i ← Array.index_usize g e
    let i1 ← Array.index_usize g e
    let o1 ← Array.index_usize pair i1
    let g1 ← Slice.index_usize given k
    let (tags2, sums1) ← keygen.take_set me w i kd o1 g1 tags1 sums
    ok (cont (iter1, tags2, sums1))

/-- [nunatak_stateless::keygen::take_tags]: loop 2:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (w : Std.Usize) (g : Array Std.Usize 2#usize) (k : Std.Usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, tags2, sums1) => keygen.take_tags_loop0_loop0_loop0.body me kd
      pair given w g k iter1 tags2 sums1)
    (iter, tags1, sums)

/-- [nunatak_stateless::keygen::take_tags]: loop body 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop0.body
  (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given) (w : Std.Usize)
  (g : Array Std.Usize 2#usize) (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)) ((Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags1, sums))
  | some k =>
    let (tags2, sums1) ←
      keygen.take_tags_loop0_loop0_loop0 { start := 0#usize, «end» := 2#usize }
        me kd pair given tags1 sums w g k
    ok (cont (iter1, tags2, sums1))

/-- [nunatak_stateless::keygen::take_tags]: loop 1:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (w : Std.Usize) (g : Array Std.Usize 2#usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, tags2, sums1) => keygen.take_tags_loop0_loop0.body me kd pair
      given w g iter1 tags2 sums1)
    (iter, tags1, sums)

/-- [nunatak_stateless::keygen::take_tags]: loop body 4:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop1_loop0.body
  (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given) (w : Std.Usize)
  (g : Array Std.Usize 2#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)) ((Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags1, sums))
  | some e =>
    let i ← Array.index_usize g e
    let i1 ← 1#usize - e
    let i2 ← Array.index_usize g i1
    let i3 ← Array.index_usize g e
    let o1 ← Array.index_usize pair i3
    let g1 ← Slice.index_usize given k
    let (tags2, sums1) ←
      keygen.take_hash me w (Array.make 2#usize [ i, i2 ]) kd o1 g1 tags1 sums
    ok (cont (iter1, tags2, sums1))

/-- [nunatak_stateless::keygen::take_tags]: loop 4:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (w : Std.Usize) (g : Array Std.Usize 2#usize) (k : Std.Usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, tags2, sums1) => keygen.take_tags_loop0_loop1_loop0.body me kd
      pair given w g k iter1 tags2 sums1)
    (iter, tags1, sums)

/-- [nunatak_stateless::keygen::take_tags]: loop body 3:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop1.body
  (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given) (w : Std.Usize)
  (g : Array Std.Usize 2#usize) (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)) ((Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags1, sums))
  | some k =>
    let (tags2, sums1) ←
      keygen.take_tags_loop0_loop1_loop0 { start := 0#usize, «end» := 2#usize }
        me kd pair given tags1 sums w g k
    ok (cont (iter1, tags2, sums1))

/-- [nunatak_stateless::keygen::take_tags]: loop 3:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.take_tags_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (w : Std.Usize) (g : Array Std.Usize 2#usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, tags2, sums1) => keygen.take_tags_loop0_loop1.body me kd pair
      given w g iter1 tags2 sums1)
    (iter, tags1, sums)

/-- [nunatak_stateless::keygen::take_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.take_tags_loop0.body
  (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given) (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)) ((Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × (Array (Array
    (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags1, sums))
  | some w =>
    if w != me
    then
      let g ← keys.givers me w
      let i := Slice.len given
      let (tags2, sums1) ←
        keygen.take_tags_loop0_loop0 { start := 0#usize, «end» := i } me kd
          pair given tags1 sums w g
      let i1 := Slice.len given
      let (tags3, sums2) ←
        keygen.take_tags_loop0_loop1 { start := 0#usize, «end» := i1 } me kd
          pair given tags2 sums1 w g
      ok (cont (iter1, tags3, sums2))
    else ok (cont (iter1, tags1, sums))

/-- [nunatak_stateless::keygen::take_tags]: loop 0:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.take_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, tags2, sums1) => keygen.take_tags_loop0.body me kd pair given
      iter1 tags2 sums1)
    (iter, tags1, sums)

/-- [nunatak_stateless::keygen::take_tags]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.take_tags
  (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (given : Slice keygen.wire.Given)
  (tags1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
  4#usize)
  (sums : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × (Array (Array (Option (Array Std.U8 64#usize)) 4#usize)
    4#usize))
  := do
  keygen.take_tags_loop0 { start := 0#usize, «end» := params.PARTIES } me kd
    pair given tags1 sums

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::finish]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.finish
  (self : keygen.Party) (delivery : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.Party)
  := do
  let r ← keygen.wire.Delivery.decode delivery
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← core.option.Option.as_ref self.done
    let (o1, as_mut_back) ← core.option.Option.as_mut self.disk.last
    match o with
    | none =>
      let o2 := as_mut_back o1
      ok (core.result.Result.Err Abort.Order,
        { self with disk := { self.disk with last := o2 } })
    | some done1 =>
      match o1 with
      | none =>
        let o2 := as_mut_back none
        ok (core.result.Result.Err Abort.Order,
          { self with disk := { self.disk with last := o2 } })
      | some last =>
        let s := alloc.vec.Vec.deref done1.body
        let v ←
          keygen.add_finals self.ids self.purpose s last.finals val.finals
        let s1 := alloc.vec.Vec.deref val.given
        let (a, a1) ←
          keygen.take_tags self.me done1.kd done1.pair s1 last.tags last.sums
        let i := alloc.vec.Vec.len v
        let i1 ← keygen.seeds.QUORUM
        if i < i1
        then
          let o2 :=
            as_mut_back (some { last with finals := v, tags := a, sums := a1 })
          ok (core.result.Result.Err Abort.Order,
            { self with disk := { self.disk with last := o2 } })
        else
          if val.last
          then
            let o2 :=
              as_mut_back (some
                {
                  last
                    with
                    finals := v, tags := a, sums := a1, finished := true
                })
            ok (core.result.Result.Ok (),
              { self with disk := { self.disk with last := o2 } })
          else
            let b ← keygen.absent self.me a
            if b
            then
              let o2 :=
                as_mut_back (some
                  { last with finals := v, tags := a, sums := a1 })
              ok (core.result.Result.Err Abort.Tag,
                { self with disk := { self.disk with last := o2 } })
            else
              let o2 :=
                as_mut_back (some
                  {
                    last
                      with
                      finals := v, tags := a, sums := a1, finished := true
                  })
              ok (core.result.Result.Ok (),
                { self with disk := { self.disk with last := o2 } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::{nunatak_stateless::keygen::Party}::finish_named]:
    Source: 'nunatak-stateless/src/keygen.rs' -/
def _root_.nunatak_stateless.keygen.Party.finish_named
  (self : keygen.Party) (delivery : Slice Std.U8) :
  Result (((Array Std.U8 64#usize) × (core.result.Result Unit Abort)) ×
    keygen.Party)
  := do
  let a ← keygen.wire.answers self.purpose self.me delivery
  let (r, self1) ← keygen.Party.finish self delivery
  ok ((a, r), self1)

end nunatak_stateless
