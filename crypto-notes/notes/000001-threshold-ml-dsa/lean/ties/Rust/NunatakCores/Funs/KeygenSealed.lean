-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.CoreSrcArrayEquality
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Keygen
import Rust.NunatakCores.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::keygen::sealed::{nunatak_cores::keygen::sealed::Maker}::new]:
    Source: 'nunatak-cores/src/keygen/sealed.rs' -/
def _root_.nunatak_cores.keygen.sealed.Maker.new
  (keys : seed_engine.keys.Keys) : Result keygen.sealed.Maker := do
  ok { keys, work := none }

/-- [nunatak_cores::keygen::sealed::{nunatak_cores::keygen::sealed::Maker}::start]:
    Source: 'nunatak-cores/src/keygen/sealed.rs' -/
def _root_.nunatak_cores.keygen.sealed.Maker.start
  (self : keygen.sealed.Maker) (profile1 : profile.Profile)
  (p : ((Option (Slice Std.U8)) × (Slice (alloc.vec.Vec Std.U8))))
  (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.sealed.Maker)
  := do
  let (dealer, kems) := p
  if profile1.sealed
  then
    let b ← key.recorded self.keys dealer kems
    if b
    then
      let r ← keygen.program profile1 self.keys.terms
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let named ← keygen.stand_in profile1 self.keys.terms
        let (plan, layout1) := val
        let (r1, keys) ←
          seed_engine.name.Salt.sealed self.keys named named fresh
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a ← seed_engine.name.Salt.impl.bytes val1
          let s ← lift (Array.to_slice a)
          let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          let z ← seed_engine.keys.Keys.digest keys
          let a1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let a2 := Array.repeat 32#usize 0#u8
          let a3 := Array.repeat 256#usize 0#u32
          let v ←
            alloc.vec.from_elem (core.clone.CloneArray 256#usize
              core.clone.CloneU32) a3 5#usize
          let a4 := Array.repeat 256#usize 0#u32
          let v1 ←
            alloc.vec.from_elem (core.clone.CloneArray 256#usize
              core.clone.CloneU32) a4 6#usize
          ok (core.result.Result.Ok out,
            {
              keys,
              work :=
                (some
                  {
                    profile := profile1,
                    terms := keys.terms,
                    me := keys.me,
                    setup := a1,
                    layout := layout1,
                    waiting := (some (val1, plan)),
                    run := none,
                    fresh := a2,
                    s1 := v,
                    s2 := v1
                  })
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, { keys, work := none })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, { self with work := none })
    else
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with work := none })
  else
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := none })

/-- [nunatak_cores::keygen::sealed::{nunatak_cores::keygen::sealed::Maker}::step]:
    Source: 'nunatak-cores/src/keygen/sealed.rs' -/
def _root_.nunatak_cores.keygen.sealed.Maker.step
  (self : keygen.sealed.Maker) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.sealed.Maker)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some work =>
    let (r, work1) ← keygen.Keygen.step work self.keys incoming
    ok (r, { self with work := (some work1) })

/-- [nunatak_cores::keygen::sealed::{nunatak_cores::keygen::sealed::Maker}::waits_for_verdict]:
    Source: 'nunatak-cores/src/keygen/sealed.rs' -/
def _root_.nunatak_cores.keygen.sealed.Maker.waits_for_verdict
  (self : keygen.sealed.Maker) : Result Bool := do
  match self.work with
  | none => ok false
  | some work => keygen.Keygen.waits_for_verdict work

/-- [nunatak_cores::keygen::sealed::{nunatak_cores::keygen::sealed::Maker}::finish]:
    Source: 'nunatak-cores/src/keygen/sealed.rs' -/
def _root_.nunatak_cores.keygen.sealed.Maker.finish
  (self : keygen.sealed.Maker) (held : Slice (Array Std.U8 64#usize))
  (reply : Slice Std.U8) :
  Result ((core.result.Result key.Share seed_engine.Abort) ×
    keygen.sealed.Maker)
  := do
  let (o, o1) := core.option.Option.take self.work
  let r ← core.option.Option.ok_or o seed_engine.Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← keygen.Keygen.finish val reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ←
        core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
          core.cmp.PartialEqU8) held val1.group.kid
      if b
      then
        ok (core.result.Result.Err seed_engine.Abort.Used,
          { self with work := o1 })
      else
        let (r2, share) ← key.Share.derive_own val1 self.keys
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let z ← seed_engine.keys.Keys.digest self.keys
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
          let share1 ← key.Share.bind share seed_engine.keys.Origin.Run s
          ok (core.result.Result.Ok share1, { self with work := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Share (core.convert.FromSame seed_engine.Abort) residual
          ok (r3, { self with work := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, { self with work := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, { self with work := o1 })

/-- [nunatak_cores::keygen::sealed::{nunatak_cores::keygen::sealed::Maker}::keys]:
    Source: 'nunatak-cores/src/keygen/sealed.rs' -/
def _root_.nunatak_cores.keygen.sealed.Maker.impl.keys
  (self : keygen.sealed.Maker) : Result seed_engine.keys.Keys := do
  ok self.keys

end nunatak_cores
