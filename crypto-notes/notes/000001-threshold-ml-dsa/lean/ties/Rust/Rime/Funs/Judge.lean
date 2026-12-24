-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.AllocSrcVecMod
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Audit
import Rust.Rime.Funs.Coordinator
import Rust.Rime.Funs.CoreSrcArrayEquality
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Session
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Spread
import Rust.Rime.Funs.Steer
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::judge::{impl core::clone::Clone for rime::judge::Record}::clone]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.Insts.CoreCloneClone.clone
  (self : judge.Record) : Result judge.Record := do
  let i ← lift (core.clone.impls.CloneU16.clone self.l)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.hd
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.tk
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.cm
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.list
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI32) self.highs
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.sd
  let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.sig
  let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.codes
  let v6 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      (core.clone.CloneArray 256#usize core.clone.CloneI32)) self.responses
  ok
    {
      l := i,
      hd := a,
      tk := a1,
      cm := v,
      list := v1,
      highs := v2,
      sd := v3,
      sig := v4,
      codes := v5,
      responses := v6
    }

/-- Trait implementation: [rime::judge::{impl core::clone::Clone for rime::judge::Record}]
    Source: 'rime/src/judge.rs' -/
@[reducible]
def _root_.rime.judge.Record.Insts.CoreCloneClone : core.clone.Clone judge.Record := {
  clone := judge.Record.Insts.CoreCloneClone.clone
}

/-- [rime::judge::convict]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.convict
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (Abort.Party failed))

/-- [rime::judge::{rime::judge::Record}::new]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.new
  (g : group.Group) (s : Std.U16) (l : Std.U16) (handle : Slice Std.U8)
  (salt : Array Std.U8 32#usize) :
  Result judge.Record
  := do
  let hd := Array.repeat 64#usize 0#u8
  let i := Slice.len handle
  let hd1 ←
    if i = 64#usize
    then
      do
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut hd)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 handle
      ok (to_slice_mut_back s2)
    else ok hd
  let tk ← audit.token g l hd1 salt s
  ok
    {
      l,
      hd := hd1,
      tk,
      cm := (alloc.vec.Vec.new Std.U8),
      list := (alloc.vec.Vec.new Std.U8),
      highs := (alloc.vec.Vec.new (Array Std.I32 256#usize)),
      sd := (alloc.vec.Vec.new Std.U8),
      sig := (alloc.vec.Vec.new Std.U8),
      codes := (alloc.vec.Vec.new Std.U8),
      responses :=
        (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I32 256#usize)))
    }

/-- [rime::judge::{rime::judge::Record}::commit]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.commit
  (self : judge.Record) (g : group.Group) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × judge.Record)
  := do
  let r ← pack.Reader.new (Abort.Party self.l)
  let count ← audit.nonces g
  let (r1, r2) ← pack.Reader.take r b 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← params.Row.part_len g.row
    let i1 ← i * count
    let (r3, r4) ← pack.Reader.take r2 b i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1
      let i2 ← params.Row.bits g.row
      let i3 ← g.row.level.k * count
      let v ← pack.take s i2 i3
      let i4 ← 128#usize * count
      let (r5, r6) ← pack.Reader.take r4 b i4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← pack.Reader.take r6 b 64#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r9 ← pack.Reader.done r8 b
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s1 := alloc.vec.Vec.deref val2
            let a ← audit.handle g s1
            let b1 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
                self.hd
            if b1
            then
              ok (core.result.Result.Ok val3,
                { self with cm := val, list := val2, highs := v })
            else
              ok (core.result.Result.Err (Abort.Party self.l),
                { self with cm := val, list := val2, highs := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r10 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r10, { self with cm := val, list := val2, highs := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r9, { self with cm := val, list := val2, highs := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r7, { self with cm := val, highs := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r5, { self with cm := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r3, self)

/-- [rime::judge::{rime::judge::Record}::audit]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.audit
  (self : judge.Record) (g : group.Group) (s : Std.U16) (j : Std.Usize)
  (ns : Slice Std.U8) :
  Result Bool
  := do
  let opened ← audit.nonce_seed g self.l j ns
  let i ← params.Row.at g.row s self.l
  let (y, drawn) ← audit.nonce g i j opened self.tk
  let high ←
    session.put_highs g y (alloc.vec.Vec.new (Array Std.I32 256#usize))
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) opened
      { «end» := 64#usize }
  let i1 ← 128#usize * j
  let i2 ← 128#usize * j
  let i3 ← i2 + 64#usize
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.list { start := i1, «end» := i3 }
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
  if b
  then
    if drawn
    then
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice (Array
          Std.I32 256#usize)) high ()
      let i4 ← g.row.level.k * j
      let i5 ← j + 1#usize
      let i6 ← g.row.level.k * i5
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
          Std.I32 256#usize)) self.highs { start := i4, «end» := i6 }
      core.slice.cmp.PartialEqSlice.eq (Array.Insts.CoreCmpPartialEqArray
        256#usize core.cmp.PartialEqI32) s3 s4
    else ok false
  else ok false

/-- [rime::judge::{rime::judge::Record}::audits]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.Record.audits_loop.body
  (self : judge.Record) (g : group.Group) (s : Std.U16) (seeds : Slice Std.U8)
  (audited : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        audited m
    let i1 ← 48#usize * m
    let i2 ← 48#usize * m
    let i3 ← i2 + 48#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i1, «end» := i3 }
    let b ← judge.Record.audit self g s i s1
    ok (cont (iter1, all && b))

/-- [rime::judge::{rime::judge::Record}::audits]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.Record.audits_loop
  (iter : core.ops.range.Range Std.Usize) (self : judge.Record)
  (g : group.Group) (s : Std.U16) (seeds : Slice Std.U8)
  (audited : alloc.vec.Vec Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => judge.Record.audits_loop.body self g s seeds audited
      iter1 all1)
    (iter, all)

/-- [rime::judge::{rime::judge::Record}::audits]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.audits
  (self : judge.Record) (g : group.Group) (s : Std.U16)
  (live : Slice Std.Usize) (seeds : Slice Std.U8) :
  Result Bool
  := do
  let i ← audit.nonces g
  let audited ← audit.others i live
  judge.Record.audits_loop { start := 0#usize, «end» := audit.AUDITS } self g s
    seeds audited true

/-- [rime::judge::{rime::judge::Record}::reveal]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.reveal
  (self : judge.Record) (g : group.Group) (x : judge.OpenSession)
  (b : Slice Std.U8) :
  Result ((core.result.Result (wipe.Wiped (alloc.vec.Vec Std.U8)) Abort) ×
    judge.Record)
  := do
  let r ← pack.Reader.new (Abort.Party self.l)
  let bits ← params.Row.bits g.row
  let (r1, r2) ← pack.Reader.take r b 48#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 48#usize * audit.AUDITS
    let (r3, r4) ← pack.Reader.take r2 b i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.take r4 b params.SIGNATURE
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← pack.Reader.done r6 b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s := alloc.vec.Vec.deref val
          let stream ← audit.commitment g self.l x.s s
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) stream { start := 64#usize }
          let i1 := alloc.vec.Vec.len self.highs
          let v ← pack.take s1 bits i1
          let s2 := alloc.vec.Vec.deref v
          let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.highs)
          let s4 ← pack.add_wrapped (-1)#i32 s2 bits s3
          let s5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              Std.U8) stream { «end» := 64#usize }
          let s6 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              Std.U8) self.cm ()
          let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s5 s6
          if b1
          then
            let v1 := deref_mut_back s4
            let s7 := alloc.vec.Vec.deref v1
            let b2 ← pack.below s7 1024#i32
            if b2
            then
              let s8 := alloc.vec.Vec.deref val2
              let b3 ← audit.signed_session g self.l x.ssid s8
              if b3
              then
                let s9 := alloc.vec.Vec.deref x.live
                let s10 := alloc.vec.Vec.deref val1
                let b4 ←
                  judge.Record.audits
                    { self with highs := v1, sd := val, sig := val2 } g 
                    x.s s9 s10
                if b4
                then
                  let s11 := alloc.vec.Vec.deref stream
                  let s12 := alloc.vec.Vec.deref x.live
                  let w ← audit.live_pad g s11 s12
                  ok (core.result.Result.Ok w,
                    { self with highs := v1, sd := val, sig := val2 })
                else
                  ok (core.result.Result.Err (Abort.Party self.l),
                    { self with highs := v1, sd := val, sig := val2 })
              else
                ok (core.result.Result.Err (Abort.Party self.l),
                  { self with highs := v1, sd := val, sig := val2 })
            else
              ok (core.result.Result.Err (Abort.Party self.l),
                { self with highs := v1, sd := val, sig := val2 })
          else
            let v1 := deref_mut_back s4
            ok (core.result.Result.Err (Abort.Party self.l),
              { self with highs := v1, sd := val, sig := val2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r8 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
          ok (r8, { self with sd := val, sig := val2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r7, { self with sd := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r5, { self with sd := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r3, self)

/-- [rime::judge::{rime::judge::Record}::excused]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.excused
  (self : judge.Record) (g : group.Group) (x : judge.OpenSession)
  (j : Std.Usize) (cs : Slice Std.U8) :
  Result Bool
  := do
  let opened ← audit.coin_seed g self.l j cs
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) opened
      { «end» := 64#usize }
  let i ← 128#usize * j
  let i1 ← i + 64#usize
  let i2 ← 128#usize * j
  let i3 ← i2 + 128#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.list { start := i1, «end» := i3 }
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then
    let i4 ← audit.coin g self.l j opened x.ssid
    let i5 ← params.Row.at g.row x.s self.l
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place)
        g.row.places i5
    ok (i4 >= p.forcing)
  else ok false

/-- [rime::judge::{rime::judge::Record}::attempt]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.attempt
  (self : judge.Record) (g : group.Group) (x : judge.OpenSession)
  (t : Slice (Array Std.I32 256#usize)) (m : Std.Usize) (b : Slice Std.U8)
  (sums : spread.Sums) :
  Result (Bool × judge.Record × spread.Sums)
  := do
  let code ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.codes m
  let j ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      x.live m
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      steer.Pick)) x.picks m
  let none1 := core.option.Option.is_none o
  let o1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      steer.Pick)) x.picks m
  let (sums1, z, passes) ←
    match code with
    | 1#uscalar =>
      match o1 with
      | none =>
        ok (sums, alloc.vec.Vec.new (Array Std.I32 256#usize), (code != 0#u8)
          ^^ none1)
      | some p =>
        do
        let z1 ← audit.read_response b
        let s := alloc.vec.Vec.deref z1
        let i ← g.row.level.k * j
        let i1 ← j + 1#usize
        let i2 ← g.row.level.k * i1
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            (Array Std.I32 256#usize)) self.highs { start := i, «end» := i2 }
        let res ← audit.residue g s p.c t s1
        let i3 ← params.Row.at g.row x.s self.l
        let p1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            params.Place) g.row.places i3
        let s2 := alloc.vec.Vec.deref z1
        let s3 := alloc.vec.Vec.deref res
        let i4 ← spread.short p1.v s2 s3
        let s4 := alloc.vec.Vec.deref z1
        let s5 := alloc.vec.Vec.deref res
        let sums2 ← spread.Sums.add sums p.c s4 s5 1#u8
        ok (sums2, z1, decide (i4 = 1#u8))
    | _ =>
      ok (sums, alloc.vec.Vec.new (Array Std.I32 256#usize), (code != 0#u8) ^^
        none1)
  let v ← alloc.vec.Vec.push self.responses z
  if passes
  then
    if code != 2#u8
    then ok (true, { self with responses := v }, sums1)
    else
      let b1 ← judge.Record.excused { self with responses := v } g x j b
      ok (b1, { self with responses := v }, sums1)
  else ok (false, { self with responses := v }, sums1)

/-- [rime::judge::place]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.place_loop.body
  (g : group.Group) (codes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some a =>
    let i ← Slice.index_usize codes a
    let i1 ← lift (core.convert.num.FromUsizeBool.from (i = 1#u8))
    let i2 ← i1 * 640#usize
    let i3 ← i2 * g.row.level.l
    let i4 ← Slice.index_usize codes a
    let i5 ← lift (core.convert.num.FromUsizeBool.from (i4 = 2#u8))
    let i6 ← i5 * 48#usize
    let i7 ← i3 + i6
    let at1 ← «at» + i7
    ok (cont (iter1, at1))

/-- [rime::judge::place]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.place_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (codes : Slice Std.U8) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => judge.place_loop.body g codes iter1 at1)
    (iter, «at»)

/-- [rime::judge::place]:
    Source: 'rime/src/judge.rs' -/
@[reducible]
def _root_.rime.judge.place
  (g : group.Group) (codes : Slice Std.U8) (m : Std.Usize) :
  Result Std.Usize
  := do
  judge.place_loop { start := 0#usize, «end» := m } g codes 0#usize

/-- [rime::judge::{rime::judge::Record}::sign]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.Record.sign_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (level : params.Level)
  (i : Std.U16) (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize)
  (i3 : Std.U64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (a9 : Array Std.U8 64#usize) (i8 : Std.U16) (i9 : Std.U8) (i10 : Std.U16)
  (v9 : alloc.vec.Vec judge.Record) (v10 : alloc.vec.Vec Std.U8)
  (v11 : alloc.vec.Vec Std.U8) (a10 : Array Std.U8 64#usize)
  (a11 : Array Std.U8 64#usize) (v12 : alloc.vec.Vec Std.Usize)
  (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec (Option steer.Pick))
  (given : alloc.vec.Vec Std.U8) (t1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (self : judge.Record)
  (sums : spread.Sums) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × judge.Record ×
    spread.Sums × Bool) (judge.Record × spread.Sums × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (self, sums, all))
  | some m1 =>
    let s3 := alloc.vec.Vec.deref self.codes
    let i11 ←
      judge.place
        {
          row :=
            {
              suite := s,
              bound := b,
              wanted := b1,
              level,
              t := i,
              n := i1,
              piece := a,
              attempts := i2,
              hidden := i3,
              tilt := i4,
              off := i5,
              filter := i6,
              d := i7,
              places := v,
              estimate := a1,
              wide := a2,
              bases := v1,
              modes := a3,
              shape := a4
            },
          pid := a5,
          gid := a6,
          sid := a7,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s1,
          «public» := o,
          tr := a8,
          steer := t,
          piece := s2,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        } s3 m1
    let s4 := alloc.vec.Vec.deref self.codes
    let i12 ← m1 + 1#usize
    let i13 ←
      judge.place
        {
          row :=
            {
              suite := s,
              bound := b,
              wanted := b1,
              level,
              t := i,
              n := i1,
              piece := a,
              attempts := i2,
              hidden := i3,
              tilt := i4,
              off := i5,
              filter := i6,
              d := i7,
              places := v,
              estimate := a1,
              wide := a2,
              bases := v1,
              modes := a3,
              shape := a4
            },
          pid := a5,
          gid := a6,
          sid := a7,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s1,
          «public» := o,
          tr := a8,
          steer := t,
          piece := s2,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        } s4 i12
    let bytes ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        given { start := i11, «end» := i13 }
    let s5 := alloc.vec.Vec.deref t1
    let (b2, self1, sums1) ←
      judge.Record.attempt self
        {
          row :=
            {
              suite := s,
              bound := b,
              wanted := b1,
              level,
              t := i,
              n := i1,
              piece := a,
              attempts := i2,
              hidden := i3,
              tilt := i4,
              off := i5,
              filter := i6,
              d := i7,
              places := v,
              estimate := a1,
              wide := a2,
              bases := v1,
              modes := a3,
              shape := a4
            },
          pid := a5,
          gid := a6,
          sid := a7,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s1,
          «public» := o,
          tr := a8,
          steer := t,
          piece := s2,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        }
        {
          gid := a9,
          s := i8,
          step := i9,
          quiet := i10,
          records := v9,
          ctx := v10,
          msg := v11,
          mu := a10,
          ssid := a11,
          live := v12,
          sum := v13,
          picks := v14
        } s5 m1 bytes sums
    ok (cont (iter1, self1, sums1, all && b2))

/-- [rime::judge::{rime::judge::Record}::sign]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.Record.sign_loop
  (iter : core.ops.range.Range Std.Usize) (self : judge.Record)
  (s : params.Suite) (b : Bool) (b1 : Bool) (level : params.Level)
  (i : Std.U16) (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize)
  (i3 : Std.U64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (a9 : Array Std.U8 64#usize) (i8 : Std.U16) (i9 : Std.U8) (i10 : Std.U16)
  (v9 : alloc.vec.Vec judge.Record) (v10 : alloc.vec.Vec Std.U8)
  (v11 : alloc.vec.Vec Std.U8) (a10 : Array Std.U8 64#usize)
  (a11 : Array Std.U8 64#usize) (v12 : alloc.vec.Vec Std.Usize)
  (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec (Option steer.Pick))
  (given : alloc.vec.Vec Std.U8) (t1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (sums : spread.Sums) (all : Bool) :
  Result (judge.Record × spread.Sums × Bool)
  := do
  loop
    (fun (iter1, self1, sums1, all1) => judge.Record.sign_loop.body s b b1
      level i i1 a i2 i3 i4 i5 i6 i7 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s1 o
      a8 t s2 v5 v6 v7 v8 a9 i8 i9 i10 v9 v10 v11 a10 a11 v12 v13 v14 given t1
      iter1 self1 sums1 all1)
    (iter, self, sums, all)

/-- [rime::judge::{rime::judge::Record}::sign]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.sign
  (self : judge.Record) (g : group.Group) (x : judge.OpenSession)
  (b : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × judge.Record)
  := do
  let r ← pack.Reader.new (Abort.Party self.l)
  let (r1, r2) ← pack.Reader.codes r b 2#usize g.row.attempts
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let i := alloc.vec.Vec.len val
    let i1 ← judge.place g s i
    let (r3, r4) ← pack.Reader.take r2 b i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pack.Reader.done r4 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let t ← audit.share_image g self.l x.s
        let sums ← spread.Sums.new g.row.level
        let i2 := alloc.vec.Vec.len val
        let (self1, sums1, all) ←
          judge.Record.sign_loop { start := 0#usize, «end» := i2 }
            { self with codes := val } g.row.suite g.row.bound g.row.wanted
            g.row.level g.row.t g.row.n g.row.piece g.row.attempts g.row.hidden
            g.row.tilt g.row.off g.row.filter g.row.d g.row.places
            g.row.estimate g.row.wide g.row.bases g.row.modes g.row.shape 
            g.pid g.gid g.sid g.ids g.a g.images g.pk g.set g.public 
            g.tr g.steer g.piece g.nonce g.trials g.blur g.wide x.gid 
            x.s x.step x.quiet x.records x.ctx x.msg x.mu x.ssid x.live 
            x.sum x.picks val1 t sums true
        let b1 : Bool ←
          if all
          then
            do
            let i3 ← params.Row.at g.row x.s self1.l
            let p ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                params.Place) g.row.places i3
            spread.Sums.holds sums1 g.row.level p.v
          else ok false
        let i3 ← sets.first 0#u16 self1.l b1
        let r6 ← judge.convict i3
        ok (r6, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r6, { self with codes := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r5, { self with codes := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self)

/-- [rime::judge::{rime::judge::Record}::abstentions]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.Record.abstentions_loop.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v m
    let i1 ← lift (core.convert.num.FromUsizeBool.from (i = 3#u8))
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [rime::judge::{rime::judge::Record}::abstentions]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.Record.abstentions_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => judge.Record.abstentions_loop.body v iter1 count1)
    (iter, count)

/-- [rime::judge::{rime::judge::Record}::abstentions]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.Record.abstentions (self : judge.Record) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.codes
  judge.Record.abstentions_loop { start := 0#usize, «end» := i } self.codes
    0#usize

/-- [rime::judge::empty]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.empty_loop.body
  (records : Slice judge.Record) (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize values m
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then
      let r ← Slice.index_usize records m
      let i ← r.l - 1#u16
      let i1 ← 1#u16 <<< i
      let out1 ← lift (out ||| i1)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime::judge::empty]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.empty_loop
  (iter : core.ops.range.Range Std.Usize) (records : Slice judge.Record)
  (values : Slice (alloc.vec.Vec Std.U8)) (out : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, out1) => judge.empty_loop.body records values iter1 out1)
    (iter, out)

/-- [rime::judge::empty]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.empty
  (records : Slice judge.Record) (values : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let i := Slice.len records
  judge.empty_loop { start := 0#usize, «end» := i } records values 0#u16

/-- [rime::judge::{rime::judge::OpenSession}::begin]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.begin_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : Std.U16) (handles : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize)) (signers : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (records : alloc.vec.Vec judge.Record)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (failed : Std.U16)
  (heard : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    judge.Record) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.U16 × Bool)
    ((alloc.vec.Vec judge.Record) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Std.U16 × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (records, requests, failed, heard))
  | some m1 =>
    let v9 ← Slice.index_usize handles m1
    let b2 ← alloc.vec.Vec.is_empty Global v9
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m1
    let v10 ← Slice.index_usize handles m1
    let i9 := alloc.vec.Vec.len v10
    let b3 : Bool ←
      if i9 = 64#usize
      then ok true
      else
        do
        let v11 ← Slice.index_usize handles m1
        alloc.vec.Vec.is_empty Global v11
    let failed1 ← sets.first failed i8 b3
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m1
    let v11 ← Slice.index_usize handles m1
    let s4 := alloc.vec.Vec.deref v11
    let a9 ← Slice.index_usize salts m1
    let r ←
      judge.Record.new
        {
          row :=
            {
              suite := s,
              bound := b,
              wanted := b1,
              level := l,
              t := i,
              n := i1,
              piece := a,
              attempts := i2,
              hidden := i3,
              tilt := i4,
              off := i5,
              filter := i6,
              d := i7,
              places := v,
              estimate := a1,
              wide := a2,
              bases := v1,
              modes := a3,
              shape := a4
            },
          pid := a5,
          gid := a6,
          sid := a7,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s1,
          «public» := o,
          tr := a8,
          steer := t,
          piece := s2,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        } s3 i10 s4 a9
    let records1 ← alloc.vec.Vec.push records r
    let v12 ← Slice.index_usize handles m1
    let s5 := alloc.vec.Vec.deref v12
    let a10 ← Slice.index_usize salts m1
    let s6 ← lift (Array.to_slice a10)
    let v13 ← pack.join s5 s6
    let s7 := alloc.vec.Vec.deref v13
    let a11 ← lift (core.num.U16.to_le_bytes s3)
    let s8 ← lift (Array.to_slice a11)
    let v14 ← pack.join s7 s8
    let requests1 ← alloc.vec.Vec.push requests v14
    ok (cont (iter1, records1, requests1, failed1, heard && (¬ b2)))

/-- [rime::judge::{rime::judge::OpenSession}::begin]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.begin_loop
  (iter : core.ops.range.Range Std.Usize) (s : params.Suite) (b : Bool)
  (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (a1 : Array Std.I64 7#usize) (a2 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a3 : Array Std.Usize 2#usize)
  (a4 : Array Std.I64 5#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : Std.U16) (handles : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize)) (signers : alloc.vec.Vec Std.U16)
  (records : alloc.vec.Vec judge.Record)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (failed : Std.U16)
  (heard : Bool) :
  Result ((alloc.vec.Vec judge.Record) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × Std.U16 × Bool)
  := do
  loop
    (fun (iter1, records1, requests1, failed1, heard1) =>
      judge.OpenSession.begin_loop.body s b b1 l i i1 a i2 i3 i4 i5 i6 i7 v a1
      a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s1 o a8 t s2 v5 v6 v7 v8 s3 handles salts
      signers iter1 records1 requests1 failed1 heard1)
    (iter, records, requests, failed, heard)

/-- [rime::judge::{rime::judge::OpenSession}::begin]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.begin
  (g : group.Group) (s : Std.U16) (handles : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize)) :
  Result (core.result.Result (judge.OpenSession × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let signers ← sets.members s
  let t ← lift (core.convert.num.FromUsizeU16.from g.row.t)
  let i := alloc.vec.Vec.len signers
  let inside : Bool ←
    if i = t
    then do
         let i1 ← g.row.n + 1#u16
         let i2 ← sets.place s i1
         ok (i2 = t)
    else ok false
  let f ← params.Row.form g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Open
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    if inside
    then
      let i1 := Slice.len handles
      if i1 != t
      then ok (core.result.Result.Err Abort.Refused)
      else
        let i2 := Slice.len salts
        if i2 != t
        then ok (core.result.Result.Err Abort.Refused)
        else
          let (records, requests, failed, heard) ←
            judge.OpenSession.begin_loop { start := 0#usize, «end» := t }
              g.row.suite g.row.bound g.row.wanted g.row.level g.row.t 
              g.row.n g.row.piece g.row.attempts g.row.hidden g.row.tilt
              g.row.off g.row.filter g.row.d g.row.places g.row.estimate
              g.row.wide g.row.bases g.row.modes g.row.shape g.pid g.gid 
              g.sid g.ids g.a g.images g.pk g.set g.public g.tr g.steer 
              g.piece g.nonce g.trials g.blur g.wide s handles salts signers
              (alloc.vec.Vec.new judge.Record) (alloc.vec.Vec.new
              (alloc.vec.Vec Std.U8)) 0#u16 true
          let r ← judge.convict failed
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            if heard
            then
              let a := Array.repeat 64#usize 0#u8
              let a1 := Array.repeat 64#usize 0#u8
              ok (core.result.Result.Ok
                ({
                   gid := g.gid,
                   s,
                   step := 0#u8,
                   quiet := 0#u16,
                   records,
                   ctx := (alloc.vec.Vec.new Std.U8),
                   msg := (alloc.vec.Vec.new Std.U8),
                   mu := a,
                   ssid := a1,
                   live := (alloc.vec.Vec.new Std.Usize),
                   sum := (alloc.vec.Vec.new Std.U8),
                   picks := (alloc.vec.Vec.new (Option steer.Pick))
                 }, requests))
            else ok (core.result.Result.Err Abort.Nobody)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (judge.OpenSession × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
              (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Refused)

/-- [rime::judge::{rime::judge::OpenSession}::turn]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.turn
  (self : judge.OpenSession) (g : group.Group) (step : Std.U8)
  (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec judge.Record) Abort) ×
    judge.OpenSession)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    if self.step != step
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let i := alloc.vec.Vec.len self.records
      if count != i
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let (v, v1) ←
          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault judge.Record)
            self.records
        ok (core.result.Result.Ok v,
          { self with step := core.num.U8.MAX, records := v1 })

/-- [rime::judge::{rime::judge::OpenSession}::turn_on]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.turn_on
  (self : judge.OpenSession) (g : group.Group) (step : Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec judge.Record) Abort) ×
    judge.OpenSession)
  := do
  let i := Slice.len values
  let (r, self1) ← judge.OpenSession.turn self g step i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let i1 ← judge.empty s values
    let i2 ← lift (self1.quiet ||| i1)
    ok (core.result.Result.Ok val, { self1 with quiet := i2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec judge.Record) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [rime::judge::{rime::judge::OpenSession}::silent]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.silent
  (self : judge.OpenSession) (signers : Std.U16) :
  Result judge.OpenSession
  := do
  let i ← lift (signers &&& self.s)
  let i1 ← lift (self.quiet ||| i)
  ok { self with quiet := i1 }

/-- [rime::judge::{rime::judge::OpenSession}::failing]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.failing
  (self : judge.OpenSession) (failed : Std.U16) (j : Std.U16) (passes : Bool) :
  Result Std.U16
  := do
  let b ← if passes
          then ok true
          else sets.has self.quiet j
  sets.first failed j b

/-- [rime::judge::{rime::judge::OpenSession}::judge]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.judge
  (self : judge.OpenSession) (failed : Std.U16) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← judge.convict failed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if self.quiet = 0#u16
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [rime::judge::{rime::judge::OpenSession}::committed]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.committed_loop.body
  (self : judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (records : alloc.vec.Vec judge.Record)
  (next : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    judge.Record) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.U16)
    ((alloc.vec.Vec judge.Record) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (records, next, failed))
  | some m =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        judge.Record) records m
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let (r1, r2) ← judge.Record.commit r g s
    match r1 with
    | core.result.Result.Ok hd =>
      let next1 ← alloc.vec.Vec.push next hd
      let records1 := index_mut_back r2
      ok (cont (iter1, records1, next1, failed))
    | core.result.Result.Err _ =>
      let records1 := index_mut_back r2
      let r3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          judge.Record) records1 m
      let failed1 ← judge.OpenSession.failing self failed r3.l false
      ok (cont (iter1, records1, next, failed1))

/-- [rime::judge::{rime::judge::OpenSession}::committed]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.committed_loop
  (iter : core.ops.range.Range Std.Usize) (self : judge.OpenSession)
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8))
  (records : alloc.vec.Vec judge.Record)
  (next : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (failed : Std.U16) :
  Result ((alloc.vec.Vec judge.Record) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × Std.U16)
  := do
  loop
    (fun (iter1, records1, next1, failed1) =>
      judge.OpenSession.committed_loop.body self g values iter1 records1 next1
      failed1)
    (iter, records, next, failed)

/-- [rime::judge::{rime::judge::OpenSession}::committed]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.committed
  (self : judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    judge.OpenSession)
  := do
  let (r, self1) ← judge.OpenSession.turn_on self g 0#u8 values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let (records, next, failed) ←
      judge.OpenSession.committed_loop { start := 0#usize, «end» := i } self1 g
        values val (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) 0#u16
    let r1 ← judge.OpenSession.judge self1 failed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok next, { self1 with step := 1#u8, records })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, self1)

/-- [rime::judge::{rime::judge::OpenSession}::live_sum]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.live_sum_loop0.body
  (records : Slice judge.Record) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let r ← Slice.index_usize records m
    let s := alloc.vec.Vec.deref r.highs
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
    let s2 ← pack.add_wrapped 1#i32 s bits s1
    let all1 := deref_mut_back s2
    ok (cont (iter1, all1))

/-- [rime::judge::{rime::judge::OpenSession}::live_sum]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.live_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (records : Slice judge.Record)
  (bits : Std.U32) (all : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, all1) => judge.OpenSession.live_sum_loop0.body records bits
      iter1 all1)
    (iter, all)

/-- [rime::judge::{rime::judge::OpenSession}::live_sum]: loop body 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.live_sum_loop1.body
  (g : group.Group) (v : alloc.vec.Vec Std.Usize) (bits : Std.U32)
  (all : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v m
    let i1 ← g.row.level.k * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v m
    let i3 ← i2 + 1#usize
    let i4 ← g.row.level.k * i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I32 256#usize)) all { start := i1, «end» := i4 }
    let out1 ← pack.put out s bits
    ok (cont (iter1, out1))

/-- [rime::judge::{rime::judge::OpenSession}::live_sum]: loop 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.live_sum_loop1
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (bits : Std.U32)
  (all : alloc.vec.Vec (Array Std.I32 256#usize)) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => judge.OpenSession.live_sum_loop1.body g v bits all
      iter1 out1)
    (iter, out)

/-- [rime::judge::{rime::judge::OpenSession}::live_sum]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.live_sum
  (self : judge.OpenSession) (g : group.Group) (records : Slice judge.Record) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let bits ← params.Row.bits g.row
  let i ← audit.nonces g
  let i1 ← g.row.level.k * i
  let all ← arith.zeros i1
  let i2 := Slice.len records
  let all1 ←
    judge.OpenSession.live_sum_loop0 { start := 0#usize, «end» := i2 } records
      bits all
  let i3 := alloc.vec.Vec.len self.live
  judge.OpenSession.live_sum_loop1 g { start := 0#usize, «end» := i3 }
    self.live bits all1 (alloc.vec.Vec.new Std.U8)

/-- [rime::judge::{rime::judge::OpenSession}::reveal]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.reveal_loop0.body
  (records : alloc.vec.Vec judge.Record)
  (iter : core.ops.range.Range Std.Usize) (cms : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cms)
  | some m =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
        records m
    let s := alloc.vec.Vec.deref r.cm
    let cms1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cms s
    ok (cont (iter1, cms1))

/-- [rime::judge::{rime::judge::OpenSession}::reveal]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.reveal_loop0
  (iter : core.ops.range.Range Std.Usize)
  (records : alloc.vec.Vec judge.Record) (cms : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, cms1) => judge.OpenSession.reveal_loop0.body records iter1
      cms1)
    (iter, cms)

/-- [rime::judge::{rime::judge::OpenSession}::reveal]: loop body 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.reveal_loop1.body
  (records : alloc.vec.Vec judge.Record) (body : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
        records m
    let s ← lift (Array.to_slice r.hd)
    let s1 := alloc.vec.Vec.deref body
    let v ← pack.join s s1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [rime::judge::{rime::judge::OpenSession}::reveal]: loop 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.reveal_loop1
  (iter : core.ops.range.Range Std.Usize)
  (records : alloc.vec.Vec judge.Record)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (body : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => judge.OpenSession.reveal_loop1.body records body
      iter1 out1)
    (iter, out)

/-- [rime::judge::{rime::judge::OpenSession}::reveal]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.reveal
  (self : judge.OpenSession) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (aud : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    judge.OpenSession)
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i1 := alloc.vec.Vec.len self.records
    let (r, self1) ← judge.OpenSession.turn self g 1#u8 i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 := alloc.vec.Vec.len val
      let cms ←
        judge.OpenSession.reveal_loop0 { start := 0#usize, «end» := i2 } val
          (alloc.vec.Vec.new Std.U8)
      let v ← audit.live g aud
      let s := alloc.vec.Vec.deref val
      let v1 ← judge.OpenSession.live_sum { self1 with live := v } g s
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 ctx
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 msg
      let a ← group.Group.mu g ctx msg
      let s1 := alloc.vec.Vec.deref cms
      let s2 := alloc.vec.Vec.deref v1
      let a1 ← audit.session_id g a self1.s aud s1 s2
      let s3 ← lift (Array.to_slice aud)
      let s4 := alloc.vec.Vec.deref cms
      let v4 ← pack.join s3 s4
      let s5 := alloc.vec.Vec.deref v4
      let s6 := alloc.vec.Vec.deref v1
      let body ← pack.join s5 s6
      let i3 := Slice.len ctx
      let i4 ← lift (UScalar.cast .U8 i3)
      let body1 ← alloc.vec.Vec.push body i4
      let v5 ← pack.join ctx msg
      let s7 := alloc.vec.Vec.deref v5
      let body2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s7
      let i5 := alloc.vec.Vec.len val
      let out ←
        judge.OpenSession.reveal_loop1 { start := 0#usize, «end» := i5 } val
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) body2
      ok (core.result.Result.Ok out,
        {
          self1
            with
            step := 2#u8,
            records := val,
            ctx := v2,
            msg := v3,
            mu := a,
            ssid := a1,
            live := v,
            sum := v1
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self1)

/-- [rime::judge::{rime::judge::OpenSession}::REVEAL_LEN]
    Source: 'rime/src/judge.rs' -/
@[global_simps, irreducible]
def _root_.rime.judge.OpenSession.REVEAL_LEN : Result Std.Usize := do
  let i ← 1#usize + audit.AUDITS
  let i1 ← 48#usize * i
  i1 + params.SIGNATURE

/-- [rime::judge::{rime::judge::OpenSession}::split_reply]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.split_reply
  (peer : Std.U16) (reply : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let b ← core.slice.Slice.is_empty reply
  if b
  then
    ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new
      Std.U8))
  else
    let r ← pack.Reader.new (Abort.Party peer)
    let i ← judge.OpenSession.REVEAL_LEN
    let (r1, r2) ← pack.Reader.take r reply i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r3, _) ← pack.Reader.rest r2 reply
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (val, val1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual

/-- [rime::judge::{rime::judge::OpenSession}::pair_request]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.pair_request
  (self : judge.OpenSession) (g : group.Group) (own : Std.U16)
  (reveal_request : Slice Std.U8) (own_value : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    if g.row.t != 2#u16
    then ok (core.result.Result.Err Abort.Refused)
    else
      if self.step != 2#u8
      then ok (core.result.Result.Err Abort.Refused)
      else
        let b1 ← sets.has self.s own
        if b1
        then
          if self.quiet != 0#u16
          then ok (core.result.Result.Err Abort.Nobody)
          else
            let b2 ← core.slice.Slice.is_empty own_value
            if b2
            then ok (core.result.Result.Err Abort.Nobody)
            else
              let i ← sets.place self.s own
              let r ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  judge.Record) self.records i
              let r1 ← judge.Record.Insts.CoreCloneClone.clone r
              let (r2, _) ← judge.Record.reveal r1 g self own_value
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let s ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                    own_value { «end» := 48#usize }
                let v ← pack.join reveal_request s
                let s1 := alloc.vec.Vec.deref v
                let i1 ← 1#usize + audit.AUDITS
                let i2 ← 48#usize * i1
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    own_value { start := i2 }
                let v1 ← pack.join s1 s2
                ok (core.result.Result.Ok v1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        else ok (core.result.Result.Err Abort.Refused)

/-- [rime::judge::{rime::judge::OpenSession}::sign_request]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.sign_request_loop.body
  (v : alloc.vec.Vec judge.Record) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (sigs : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sigs))
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
        v a
    let s := alloc.vec.Vec.deref r.sd
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    if a != m
    then
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          judge.Record) v a
      let s1 := alloc.vec.Vec.deref r1.sig
      let sigs1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sigs s1
      ok (cont (iter1, out1, sigs1))
    else ok (cont (iter1, out1, sigs))

/-- [rime::judge::{rime::judge::OpenSession}::sign_request]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.sign_request_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec judge.Record)
  (m : Std.Usize) (out : alloc.vec.Vec Std.U8) (sigs : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, sigs1) => judge.OpenSession.sign_request_loop.body v m
      iter1 out1 sigs1)
    (iter, out, sigs)

/-- [rime::judge::{rime::judge::OpenSession}::sign_request]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.sign_request
  (self : judge.OpenSession) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
      self.records m
  let s ← lift (Array.to_slice r.hd)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := alloc.vec.Vec.len self.records
  let (out1, sigs) ←
    judge.OpenSession.sign_request_loop { start := 0#usize, «end» := i }
      self.records m out (alloc.vec.Vec.new Std.U8)
  let s1 := alloc.vec.Vec.deref out1
  let s2 := alloc.vec.Vec.deref sigs
  pack.join s1 s2

/-- [rime::judge::{rime::judge::OpenSession}::revealed]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.revealed_loop0.body
  (self : judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (records : alloc.vec.Vec judge.Record)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (failed : Std.U16)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    judge.Record) × (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) ×
    Std.U16) ((alloc.vec.Vec judge.Record) × (alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec Std.U8))) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (records, pads, failed))
  | some m =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        judge.Record) records m
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let (r1, r2) ← judge.Record.reveal r g self s
    match r1 with
    | core.result.Result.Ok pad =>
      let pads1 ← alloc.vec.Vec.push pads pad
      let records1 := index_mut_back r2
      ok (cont (iter1, records1, pads1, failed))
    | core.result.Result.Err _ =>
      let records1 := index_mut_back r2
      let r3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          judge.Record) records1 m
      let failed1 ← judge.OpenSession.failing self failed r3.l false
      ok (cont (iter1, records1, pads, failed1))

/-- [rime::judge::{rime::judge::OpenSession}::revealed]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.revealed_loop0
  (iter : core.ops.range.Range Std.Usize) (self : judge.OpenSession)
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8))
  (records : alloc.vec.Vec judge.Record)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (failed : Std.U16)
  :
  Result ((alloc.vec.Vec judge.Record) × (alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec Std.U8))) × Std.U16)
  := do
  loop
    (fun (iter1, records1, pads1, failed1) =>
      judge.OpenSession.revealed_loop0.body self g values iter1 records1 pads1
      failed1)
    (iter, records, pads, failed)

/-- [rime::judge::{rime::judge::OpenSession}::revealed]: loop body 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.revealed_loop1.body
  (a : Array Std.U8 64#usize) (i : Std.U16) (i1 : Std.U16)
  (records : alloc.vec.Vec judge.Record) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v5 ←
      judge.OpenSession.sign_request
        {
          gid := a,
          s := i,
          step := 3#u8,
          quiet := i1,
          records,
          ctx := v,
          msg := v1,
          mu := a1,
          ssid := a2,
          live := v2,
          sum := v3,
          picks := v4
        } m
    let out1 ← alloc.vec.Vec.push out v5
    ok (cont (iter1, out1))

/-- [rime::judge::{rime::judge::OpenSession}::revealed]: loop 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.revealed_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U16) (i1 : Std.U16) (records : alloc.vec.Vec judge.Record)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec (Option steer.Pick))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => judge.OpenSession.revealed_loop1.body a i i1 records
      v v1 a1 a2 v2 v3 v4 iter1 out1)
    (iter, out)

/-- [rime::judge::{rime::judge::OpenSession}::revealed]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.revealed
  (self : judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    judge.OpenSession)
  := do
  let (r, self1) ← judge.OpenSession.turn_on self g 2#u8 values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let (records, pads, failed) ←
      judge.OpenSession.revealed_loop0 { start := 0#usize, «end» := i } self1 g
        values val (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8)))
        0#u16
    let r1 ← judge.OpenSession.judge self1 failed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref self1.sum
      let s1 := alloc.vec.Vec.deref pads
      let v ← session.steer_all g self1.mu s s1
      let s2 := alloc.vec.Vec.deref v
      let b ← session.some s2
      if b
      then
        let i1 := Slice.len values
        let out ←
          judge.OpenSession.revealed_loop1 { start := 0#usize, «end» := i1 }
            self1.gid self1.s self1.quiet records self1.ctx self1.msg 
            self1.mu self1.ssid self1.live self1.sum v (alloc.vec.Vec.new
            (alloc.vec.Vec Std.U8))
        ok (core.result.Result.Ok out,
          { self1 with step := 3#u8, records, picks := v })
      else ok (core.result.Result.Err Abort.Nobody, { self1 with picks := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, self1)

/-- [rime::judge::{rime::judge::OpenSession}::answered]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.answered_loop.body
  (v : alloc.vec.Vec judge.Record) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
        v a
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        r.codes m
    ok (cont (iter1, all && (i = 1#u8)))

/-- [rime::judge::{rime::judge::OpenSession}::answered]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.answered_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec judge.Record)
  (m : Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => judge.OpenSession.answered_loop.body v m iter1 all1)
    (iter, all)

/-- [rime::judge::{rime::judge::OpenSession}::answered]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.answered
  (self : judge.OpenSession) (m : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.records
  judge.OpenSession.answered_loop { start := 0#usize, «end» := i } self.records
    m true

/-- [rime::judge::{rime::judge::OpenSession}::combine]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.combine_loop.body
  (v : alloc.vec.Vec judge.Record) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
        v a
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I32 256#usize))) r.responses m
    let s := alloc.vec.Vec.deref v1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let s2 ← arith.add_mod 1#i32 s s1
    let z1 := deref_mut_back s2
    ok (cont (iter1, z1))

/-- [rime::judge::{rime::judge::OpenSession}::combine]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.combine_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec judge.Record)
  (m : Std.Usize) (z : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, z1) => judge.OpenSession.combine_loop.body v m iter1 z1)
    (iter, z)

/-- [rime::judge::{rime::judge::OpenSession}::combine]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.combine
  (self : judge.OpenSession) (g : group.Group) (m : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let z ← arith.zeros g.row.level.l
  let i := alloc.vec.Vec.len self.records
  let z1 ←
    judge.OpenSession.combine_loop { start := 0#usize, «end» := i }
      self.records m z
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      steer.Pick)) self.picks m
  match o with
  | none => ok none
  | some p =>
    let b ← judge.OpenSession.answered self m
    if b
    then
      let v ← steer.offset g.row.level p.shift
      let s := alloc.vec.Vec.deref v
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z1)
      let s2 ← arith.add_mod 1#i32 s s1
      let z2 := deref_mut_back s2
      let s3 := alloc.vec.Vec.deref z2
      let s4 := alloc.vec.Vec.deref self.ctx
      let s5 := alloc.vec.Vec.deref self.msg
      coordinator.signature g p s3 s4 s5
    else ok none

/-- [rime::judge::{rime::judge::OpenSession}::signed]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.signed_loop0.body
  (self : judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (records : alloc.vec.Vec judge.Record) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    judge.Record) × Std.U16) ((alloc.vec.Vec judge.Record) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (records, failed))
  | some m =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        judge.Record) records m
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let (r1, r2) ← judge.Record.sign r g self s
    let passes ← core.result.Result.is_ok r1
    let records1 := index_mut_back r2
    let r3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
        records1 m
    let failed1 ← judge.OpenSession.failing self failed r3.l passes
    ok (cont (iter1, records1, failed1))

/-- [rime::judge::{rime::judge::OpenSession}::signed]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.signed_loop0
  (iter : core.ops.range.Range Std.Usize) (self : judge.OpenSession)
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8))
  (records : alloc.vec.Vec judge.Record) (failed : Std.U16) :
  Result ((alloc.vec.Vec judge.Record) × Std.U16)
  := do
  loop
    (fun (iter1, records1, failed1) => judge.OpenSession.signed_loop0.body self
      g values iter1 records1 failed1)
    (iter, records, failed)

/-- [rime::judge::{rime::judge::OpenSession}::signed]: loop body 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.signed_loop1.body
  (a : Array Std.U8 64#usize) (i : Std.U16) (i1 : Std.U16)
  (records : alloc.vec.Vec judge.Record) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec (Option steer.Pick))
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (sig : Option (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.vec.Vec Std.U8))) (Option (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sig)
  | some m =>
    let b := core.option.Option.is_none sig
    if b
    then
      let sig1 ←
        judge.OpenSession.combine
          {
            gid := a,
            s := i,
            step := 4#u8,
            quiet := i1,
            records,
            ctx := v,
            msg := v1,
            mu := a1,
            ssid := a2,
            live := v2,
            sum := v3,
            picks := v4
          } g m
      ok (cont (iter1, sig1))
    else ok (cont (iter1, sig))

/-- [rime::judge::{rime::judge::OpenSession}::signed]: loop 1:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.signed_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U16) (i1 : Std.U16) (records : alloc.vec.Vec judge.Record)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec (Option steer.Pick)) (g : group.Group)
  (sig : Option (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, sig1) => judge.OpenSession.signed_loop1.body a i i1 records v
      v1 a1 a2 v2 v3 v4 g iter1 sig1)
    (iter, sig)

/-- [rime::judge::{rime::judge::OpenSession}::signed]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.signed
  (self : judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    judge.OpenSession)
  := do
  let (r, self1) ← judge.OpenSession.turn_on self g 3#u8 values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let (records, failed) ←
      judge.OpenSession.signed_loop0 { start := 0#usize, «end» := i } self1 g
        values val 0#u16
    let r1 ← judge.OpenSession.judge self1 failed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len self1.live
      let sig ←
        judge.OpenSession.signed_loop1 { start := 0#usize, «end» := i1 }
          self1.gid self1.s self1.quiet records self1.ctx self1.msg self1.mu
          self1.ssid self1.live self1.sum self1.picks g none
      ok (core.result.Result.Ok sig, { self1 with step := 4#u8, records })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [rime::judge::{rime::judge::OpenSession}::attempts]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.attempts_loop.body
  (a : Array Std.U8 64#usize) (i : Std.U16) (i1 : Std.U8) (i2 : Std.U16)
  (v : alloc.vec.Vec judge.Record) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (made : Std.U64) (passed : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (made, passed))
  | some m =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        steer.Pick)) v5 m
    let b := core.option.Option.is_some o1
    let i3 ← lift (core.convert.num.FromU64Bool.from b)
    let made1 ← made + i3
    let b1 : Bool ←
      if i1 = 4#u8
      then
        judge.OpenSession.answered
          {
            gid := a,
            s := i,
            step := i1,
            quiet := i2,
            records := v,
            ctx := v1,
            msg := v2,
            mu := a1,
            ssid := a2,
            live := v3,
            sum := v4,
            picks := v5
          } m
      else ok false
    let i4 ← lift (core.convert.num.FromU64Bool.from b1)
    let passed1 ← passed + i4
    ok (cont (iter1, made1, passed1))

/-- [rime::judge::{rime::judge::OpenSession}::attempts]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.attempts_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U16) (i1 : Std.U8) (i2 : Std.U16) (v : alloc.vec.Vec judge.Record)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec (Option steer.Pick)) (made : Std.U64) (passed : Std.U64)
  :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, made1, passed1) => judge.OpenSession.attempts_loop.body a i i1
      i2 v v1 v2 a1 a2 v3 v4 v5 iter1 made1 passed1)
    (iter, made, passed)

/-- [rime::judge::{rime::judge::OpenSession}::attempts]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.attempts
  (self : judge.OpenSession) : Result (Std.U64 × Std.U64) := do
  let i := alloc.vec.Vec.len self.picks
  judge.OpenSession.attempts_loop { start := 0#usize, «end» := i } self.gid
    self.s self.step self.quiet self.records self.ctx self.msg self.mu
    self.ssid self.live self.sum self.picks 0#u64 0#u64

/-- [rime::judge::{rime::judge::OpenSession}::abstainers]: loop body 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop_body]
def _root_.rime.judge.OpenSession.abstainers_loop.body
  (v : alloc.vec.Vec judge.Record) (iter : core.ops.range.Range Std.Usize)
  (most : Std.Usize) (set : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U16)
    Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some m =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record)
        v m
    let count ← judge.Record.abstentions r
    let (most1, set1) ←
      if count > most
      then ok (count, 0#u16)
      else ok (most, set)
    if count = most1
    then
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          judge.Record) v m
      let i ← r1.l - 1#u16
      let i1 ← 1#u16 <<< i
      let set2 ← lift (set1 ||| i1)
      ok (cont (iter1, most1, set2))
    else ok (cont (iter1, most1, set1))

/-- [rime::judge::{rime::judge::OpenSession}::abstainers]: loop 0:
    Source: 'rime/src/judge.rs' -/
@[rust_loop]
def _root_.rime.judge.OpenSession.abstainers_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec judge.Record)
  (most : Std.Usize) (set : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, most1, set1) => judge.OpenSession.abstainers_loop.body v iter1
      most1 set1)
    (iter, most, set)

/-- [rime::judge::{rime::judge::OpenSession}::abstainers]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.abstainers
  (self : judge.OpenSession) : Result Std.U16 := do
  let i := alloc.vec.Vec.len self.records
  judge.OpenSession.abstainers_loop { start := 0#usize, «end» := i }
    self.records 1#usize 0#u16

/-- [rime::judge::{rime::judge::OpenSession}::suspects]:
    Source: 'rime/src/judge.rs' -/
def _root_.rime.judge.OpenSession.suspects
  (self : judge.OpenSession) : Result Std.U16 := do
  if self.quiet != 0#u16
  then ok self.quiet
  else judge.OpenSession.abstainers self

end rime
