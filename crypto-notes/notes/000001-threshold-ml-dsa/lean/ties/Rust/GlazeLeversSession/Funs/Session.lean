-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversSession.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLeversSession.Funs.ZeroizeSrcLib
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::session::LANES]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.session.LANES : Std.Usize := 5#usize

/-- [glaze_lasting_levers::check::powers]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.powers_loop.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← m - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) out i
    let i1 ← l - 1#usize
    let top ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v i1
    let next ←
      alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
        glaze_lasting.zq.Zq.ZERO l
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        glaze_lasting.zq.Zq) next { start := 1#usize }
    let i2 ← m - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) out i2
    let i3 ← l - 1#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        glaze_lasting.zq.Zq) v1 { «end» := i3 }
    let s2 ←
      core.slice.Slice.copy_from_slice glaze_lasting.zq.Zq.Insts.CoreMarkerCopy
        s s1
    let z ← glaze_lasting.zq.Zq.from_u64 4#u64
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul top z
    let next1 := index_mut_back s2
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) next1 0#usize
    let next2 := index_mut_back1 z1
    let (z2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) next2 1#usize
    let z3 ←
      glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z2 top
    let next3 := index_mut_back2 z3
    let out1 ← alloc.vec.Vec.push out next3
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::check::powers]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.powers_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => check.powers_loop.body l iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::check::powers]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.powers
  (beta : Slice glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let l := Slice.len beta
  let v ←
    alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone beta
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      glaze_lasting.zq.Zq) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  check.powers_loop { start := 1#usize, «end» := l } l ret

/-- [glaze_lasting_levers::check::joined]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.joined_loop.body
  (beta : Slice (alloc.vec.Vec glaze_lasting.zq.Zq))
  (both : Slice glaze_lasting.zq.Zq) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Zq)
    glaze_lasting.zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize beta m
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v l
    let i := Slice.len beta
    let i1 ← i + m
    let z1 ← Slice.index_usize both i1
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
    let out1 ←
      glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign out z2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::check::joined]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (beta : Slice (alloc.vec.Vec glaze_lasting.zq.Zq))
  (both : Slice glaze_lasting.zq.Zq) (l : Std.Usize)
  (out : glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  loop
    (fun (iter1, out1) => check.joined_loop.body beta both l iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::check::joined]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.joined
  (beta : Slice (alloc.vec.Vec glaze_lasting.zq.Zq))
  (both : Slice glaze_lasting.zq.Zq) (l : Std.Usize) :
  Result glaze_lasting.zq.Zq
  := do
  let out ← Slice.index_usize both l
  let i := Slice.len beta
  check.joined_loop { start := 0#usize, «end» := i } beta both l out

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::rows]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Plan.rows (self : session.Plan) : Result Std.Usize := do
  let c ← class.Class.constants self.class
  ok c.rows

/-- [glaze_lasting_levers::session::CLAIMS]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.session.CLAIMS : Std.Usize := 3#usize

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::first]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Plan.first
  (self : session.Plan) (group : Std.Usize) : Result Std.Usize := do
  let i ← session.Plan.rows self
  let i1 ← 2#usize * session.CLAIMS
  let i2 ← i + i1
  let i3 ← i2 + glaze_lasting_samples.params.TOSSED
  let i4 ← 2#usize * session.LANES
  let i5 ← i4 * group
  i3 + i5

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::pads]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Plan.pads (self : session.Plan) : Result Std.Usize := do
  let i ← 2#usize * session.CLAIMS
  let i1 ← 2#usize * session.LANES
  let i2 ← i1 * self.groups
  i + i2

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::toward]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.toward
  (self : session.Session) (place : Std.Usize) (group : Std.Usize) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  let i ← session.Plan.pads self.plan
  let i1 ← i * place
  let i2 ← 2#usize * session.CLAIMS
  let i3 ← i1 + i2
  let i4 ← 2#usize * session.LANES
  let i5 ← i4 * group
  let «at» ← i3 + i5
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.pads
  let i6 ← 2#usize * session.LANES
  let i7 ← «at» + i6
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    glaze_lasting.zq.Zq) v { start := «at», «end» := i7 }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::erase]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.erase_loop0.body
  («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v1 : alloc.vec.Vec session.Macs)
  (v2 : alloc.vec.Vec session.Macs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) ×
    (alloc.vec.Vec session.Macs) × (alloc.vec.Vec session.Macs))
    ((alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) × (alloc.vec.Vec session.Macs) × (alloc.vec.Vec
    session.Macs)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some k =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) v k
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_lasting.zq.Zq) v3 { start := «from», «end» := «to» }
    let s2 ←
      core.slice.Slice.fill glaze_lasting.zq.Zq.Insts.CoreCloneClone s1
        glaze_lasting.zq.Zq.ZERO
    let (m, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        session.Macs) v1 k
    let (v4, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) m.joined
    let (s3, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_lasting.zq.Zq) v4 { start := «from», «end» := «to» }
    let s4 ←
      core.slice.Slice.fill glaze_lasting.zq.Zq.Insts.CoreCloneClone s3
        glaze_lasting.zq.Zq.ZERO
    let (m1, index_mut_back4) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        session.Macs) v2 k
    let (v5, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) m1.joined
    let (s5, index_mut_back5) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_lasting.zq.Zq) v5 { start := «from», «end» := «to» }
    let s6 ←
      core.slice.Slice.fill glaze_lasting.zq.Zq.Insts.CoreCloneClone s5
        glaze_lasting.zq.Zq.ZERO
    let v6 := index_mut_back5 s6
    let s7 := deref_mut_back2 v6
    let v7 := index_mut_back4 { m1 with joined := s7 }
    let v8 := index_mut_back3 s4
    let s8 := deref_mut_back1 v8
    let v9 := index_mut_back2 { m with joined := s8 }
    let v10 := index_mut_back1 s2
    let s9 := deref_mut_back v10
    let v11 := index_mut_back s9
    ok (cont (iter1, v11, v9, v7))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::erase]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.erase_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v1 : alloc.vec.Vec session.Macs)
  (v2 : alloc.vec.Vec session.Macs) («from» : Std.Usize) («to» : Std.Usize) :
  Result ((alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) × (alloc.vec.Vec session.Macs) × (alloc.vec.Vec
    session.Macs))
  := do
  loop
    (fun (iter1, v3, v4, v5) => session.Session.erase_loop0.body «from» «to»
      iter1 v3 v4 v5)
    (iter, v, v1, v2)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::erase]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.erase_loop1.body
  («to» : Std.Usize) (each : Std.Usize) (groups : Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some place =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let i ← each * place
    let i1 ← i + first
    let i2 ← each * place
    let i3 ← i2 + «to»
    let i4 ← i3 - groups
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_lasting.zq.Zq) v { start := i1, «end» := i4 }
    let s2 ←
      core.slice.Slice.fill glaze_lasting.zq.Zq.Insts.CoreCloneClone s1
        glaze_lasting.zq.Zq.ZERO
    let v1 := index_mut_back s2
    let s3 := deref_mut_back v1
    ok (cont (iter1, s3))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::erase]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.erase_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  («to» : Std.Usize) (each : Std.Usize) (groups : Std.Usize)
  (first : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, s1) => session.Session.erase_loop1.body «to» each groups first
      iter1 s1)
    (iter, s)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::erase]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.erase
  (self : session.Session) («from» : Std.Usize) («to» : Std.Usize) :
  Result session.Session
  := do
  let i := alloc.vec.Vec.len self.held
  let (v, v1, v2) ←
    session.Session.erase_loop0 { start := 0#usize, «end» := i } self.held
      self.tags self.keys «from» «to»
  let each ← session.Plan.pads self.plan
  let i1 ← session.Plan.first self.plan 0#usize
  let i2 ← 2#usize * session.CLAIMS
  let groups ← i1 - i2
  let first ← if «from» = 0#usize
              then ok 0#usize
              else «from» - groups
  let i3 ← glaze_lasting.pairs.Pairs.len self.pairs
  let s ←
    session.Session.erase_loop1 { start := 0#usize, «end» := i3 } self.pads
      «to» each groups first
  ok { self with pads := s, held := v, tags := v1, keys := v2 }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::admitted]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.admitted
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded) :
  Result (core.result.Result Unit glaze_lasting.error.Abort)
  := do
  let s := alloc.vec.Vec.deref self.pairs.set
  glaze_lasting_samples.store.Loaded.admits loaded self.load s

/-- [glaze_lasting_levers::session::READY]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.session.READY : Std.U8 := 8#u8

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::ready]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.ready (self : session.Session) : Result Bool := do
  ok (self.stage = session.READY)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::others]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.others_loop.body
  (p : glaze_lasting.pairs.Pairs) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some place =>
    if place != p.place
    then let out1 ← alloc.vec.Vec.push out place
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::others]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.others_loop
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => session.Session.others_loop.body p iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::others]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.others
  (self : session.Session) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← glaze_lasting.pairs.Pairs.len self.pairs
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 ← glaze_lasting.pairs.Pairs.len self.pairs
  session.Session.others_loop { start := 0#usize, «end» := i1 } self.pairs out

/-- [glaze_lasting_levers::session::hashed]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.hashed
  (context : Array Std.U8 64#usize) (a : Array Std.Usize 2#usize)
  (message : Slice Std.U8) (sums : Slice glaze_lasting.zq.Zq) :
  Result (Array Std.U8 64#usize)
  := do
  let prover ← Array.index_usize a 0#usize
  let verifier ← Array.index_usize a 1#usize
  let i := Slice.len sums
  let i1 ← glaze_lasting.zq.bytes i
  let i2 ← i1 + 32#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let bytes ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let v2 ← glaze_lasting.zq.pack sums v1
  let s ← lift (Array.to_slice context)
  let bytes1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let s1 := alloc.vec.Vec.deref v3
  glaze_lasting_samples.samples.hash s prover verifier message s1

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::tagged]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.tagged
  (self : session.Session) (place : Std.Usize) (step : Std.U8)
  (context : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice context)
  let o ← glaze_lasting.pairs.Pairs.handed self.pairs place step s bytes
  ok (core.option.Option.is_some o)

/-- [glaze_lasting_levers::session::message]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.message
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (Option ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len bytes
  let cut ← i - 64#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := cut }
  let o ← glaze_lasting.zq.unpack s count
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := cut }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := cut }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    ok (some (val, v, v1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec Std.U8) ×
      (alloc.vec.Vec Std.U8)) residual

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::read]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.read_loop0.body
  (self : session.Session) (step : Std.U8) (context : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (others : alloc.vec.Vec Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tagged : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tagged)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let i1 ← size * k
    let i2 ← k + 1#usize
    let i3 ← size * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let b ← session.Session.tagged self i step context s
    ok (cont (iter1, tagged && b))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::read]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.read_loop0
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (step : Std.U8) (context : Array Std.U8 64#usize) (bytes : Slice Std.U8)
  (others : alloc.vec.Vec Std.Usize) (size : Std.Usize) (tagged : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, tagged1) => session.Session.read_loop0.body self step context
      bytes others size iter1 tagged1)
    (iter, tagged)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::read]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.read_loop1.body
  (bytes : Slice Std.U8) (count : Std.Usize) (cut : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
  Std.U8) × (alloc.vec.Vec Std.U8))) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8))) × Bool) ((alloc.vec.Vec ((alloc.vec.Vec
    glaze_lasting.zq.Zq) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fits))
  | some k =>
    let i ← size * k
    let i1 ← size * k
    let i2 ← i1 + cut
    let i3 ← i2 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i3 }
    let o1 ← session.message s count
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some read =>
      let out1 ← alloc.vec.Vec.push out read
      ok (cont (iter1, out1, fits))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::read]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.read_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (count : Std.Usize) (cut : Std.Usize) (size : Std.Usize)
  (out : alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
  Std.U8) × (alloc.vec.Vec Std.U8))) (fits : Bool) :
  Result ((alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8))) × Bool)
  := do
  loop
    (fun (iter1, out1, fits1) => session.Session.read_loop1.body bytes count
      cut size iter1 out1 fits1)
    (iter, out, fits)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::read]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.read
  (self : session.Session) (step : Std.U8) (context : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec ((alloc.vec.Vec
    glaze_lasting.zq.Zq) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
    glaze_lasting.error.Abort)
  := do
  let others ← session.Session.others self
  let cut ← glaze_lasting.zq.bytes count
  let i ← cut + 64#usize
  let size ← i + glaze_lasting.pairs.TAG
  let i1 := Slice.len bytes
  let i2 := alloc.vec.Vec.len others
  let i3 ← size * i2
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form (i1 = i3)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i4 := alloc.vec.Vec.len others
    let tagged ←
      session.Session.read_loop0 { start := 0#usize, «end» := i4 } self step
        context bytes others size true
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Tag tagged
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i5 := alloc.vec.Vec.len others
      let out :=
        alloc.vec.Vec.with_capacity ((alloc.vec.Vec glaze_lasting.zq.Zq) ×
          (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) i5
      let i6 := alloc.vec.Vec.len others
      let (out1, fits) ←
        session.Session.read_loop1 { start := 0#usize, «end» := i6 } bytes
          count cut size out true
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form fits
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
          Std.U8) × (alloc.vec.Vec Std.U8))) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
        Std.U8) × (alloc.vec.Vec Std.U8))) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
      Std.U8) × (alloc.vec.Vec Std.U8))) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::partners]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.partners_loop.body
  (self : session.Session) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) out
        k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.pairs.set i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        out k
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::partners]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.partners_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => session.Session.partners_loop.body self iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::partners]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.partners
  (self : session.Session) : Result (alloc.vec.Vec Std.Usize) := do
  let out ← session.Session.others self
  let i := alloc.vec.Vec.len out
  session.Session.partners_loop { start := 0#usize, «end» := i } self out

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::constants]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.constants
  (self : session.Session) : Result class.Constants := do
  class.Class.constants self.plan.class

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::passed]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.passed
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (failed : Std.U64) :
  Result (core.result.Result Unit glaze_lasting.error.Abort)
  := do
  let admitted ← session.Session.admitted self loaded
  let (admitted1, b) ←
    match admitted with
    | core.result.Result.Ok _ => ok (core.result.Result.Ok (), true)
    | core.result.Result.Err a =>
      do
      let b1 : Bool ←
        match a with
        | glaze_lasting.error.Abort.Engine _ => ok false
        | glaze_lasting.error.Abort.Task => ok false
        | glaze_lasting.error.Abort.Form => ok false
        | glaze_lasting.error.Abort.State => ok false
        | glaze_lasting.error.Abort.Bytes => ok false
        | glaze_lasting.error.Abort.Tag => ok false
        | glaze_lasting.error.Abort.Opening => ok false
        | glaze_lasting.error.Abort.Marked => ok true
        | glaze_lasting.error.Abort.Unwritten => ok false
        | glaze_lasting.error.Abort.Column => ok false
        | glaze_lasting.error.Abort.Matrix => ok false
        | glaze_lasting.error.Abort.OwnProjection => ok false
        | glaze_lasting.error.Abort.Projection => ok false
        | glaze_lasting.error.Abort.Early => ok false
        | glaze_lasting.error.Abort.Square => ok false
        | glaze_lasting.error.Abort.LaneBound => ok false
        | glaze_lasting.error.Abort.LaneClass => ok false
        | glaze_lasting.error.Abort.Transfer => ok false
        | glaze_lasting.error.Abort.Tie => ok false
        | glaze_lasting.error.Abort.Proof => ok false
        | glaze_lasting.error.Abort.Nobody => ok false
        | glaze_lasting.error.Abort.Faulty => ok false
      ok (admitted, b1)
  if b
  then
    let r ←
      glaze_lasting.error.check glaze_lasting.error.Abort.Column (failed =
        0#u64)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok admitted1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
  else ok admitted1

/-- [glaze_lasting_levers::session::WIPE]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.session.WIPE : Result Std.Usize := 1#usize <<< 16#i32

/-- [glaze_lasting_levers::session::UPLOAD]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.session.UPLOAD : Std.U8 := 1#u8

/-- [glaze_lasting_levers::session::EARLY]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.session.EARLY : Std.U8 := 5#u8

/-- [glaze_lasting_levers::session::WIDTH]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.session.WIDTH : Std.U32 := 132#u32

/-- [glaze_lasting_levers::session::ENDED]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.session.ENDED : Std.U8 := core.num.U8.MAX

/-- [glaze_lasting_levers::session::{impl core::clone::Clone for glaze_lasting_levers::session::Plan}::clone]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Plan.Insts.CoreCloneClone.clone
  (self : session.Plan) : Result session.Plan := do
  let c ← class.Class.Insts.CoreCloneClone.clone self.class
  let i ← lift (core.clone.impls.CloneUsize.clone self.samples)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 2#usize
      core.clone.CloneUsize) self.products
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.last)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.groups)
  ok { «class» := c, samples := i, products := v, last := i1, groups := i2 }

/-- Trait implementation: [glaze_lasting_levers::session::{impl core::clone::Clone for glaze_lasting_levers::session::Plan}]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.session.Plan.Insts.CoreCloneClone : core.clone.Clone session.Plan := {
  clone := session.Plan.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::fits]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Plan.fits_loop.body
  (self : session.Plan) (p : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some e =>
    let (iter2, b) ←
      if e < self.samples
      then
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.Usize 2#usize)) p e
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a
            (Array.make 2#usize [ e, e ])
        ok (iter1, b1)
      else
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.Usize 2#usize)) p e
        let i ← Array.index_usize a 0#usize
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.Usize 2#usize)) p e
        let i1 ← Array.index_usize a1 1#usize
        let b1 : Bool ←
          if i < i1
          then
            do
            let a2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.Usize 2#usize)) p e
            let i2 ← Array.index_usize a2 1#usize
            ok (i2 < self.samples)
          else ok false
        ok (iter1, b1)
    let b1 : Bool ←
      if e <= self.samples
      then ok true
      else
        do
        let i ← e - 1#usize
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.Usize 2#usize)) p i
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.Usize 2#usize)) p e
        Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdUsize a a1
    ok (cont (iter2, (fits && b) && b1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::fits]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Plan.fits_loop
  (self : session.Plan) (iter : core.ops.range.Range Std.Usize)
  (p : alloc.vec.Vec (Array Std.Usize 2#usize)) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => session.Plan.fits_loop.body self p iter1 fits1)
    (iter, fits)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::fits]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Plan.fits (self : session.Plan) : Result Bool := do
  let fits : Bool ←
    if 0#usize < self.samples
    then
      do
      let i ← glaze_lasting_samples.params.DEGREE * self.samples
      let c ← class.Class.constants self.class
      if i <= c.slots
      then ok (self.last <= self.samples)
      else ok false
    else ok false
  let b : Bool ←
    if self.groups <= glaze_lasting_samples.params.MOST_GROUPS
    then
      let i := alloc.vec.Vec.len self.products
      if self.samples <= i
      then
        do
        let i1 := alloc.vec.Vec.len self.products
        let i2 ← 2#usize * i1
        let i3 ← 5#usize * self.samples
        ok (i2 <= i3)
      else ok false
    else ok false
  let i := alloc.vec.Vec.len self.products
  session.Plan.fits_loop self { start := 0#usize, «end» := i } self.products
    (fits && b)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::handed]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Plan.handed (self : session.Plan) : Result Std.Usize := do
  let i ← session.Plan.first self self.groups
  let i1 ← session.Plan.rows self
  i - i1

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Plan}::bits]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Plan.bits (self : session.Plan) : Result Std.U32 := do
  let c ← class.Class.constants self.class
  session.WIDTH - c.cut

/-- [glaze_lasting_levers::session::{impl core::clone::Clone for glaze_lasting_levers::session::Step}::clone]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Step.Insts.CoreCloneClone.clone
  (self : session.Step) : Result session.Step := do
  ok self

/-- Trait implementation: [glaze_lasting_levers::session::{impl core::clone::Clone for glaze_lasting_levers::session::Step}]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.session.Step.Insts.CoreCloneClone : core.clone.Clone session.Step := {
  clone := session.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_levers::session::{impl core::marker::Copy for glaze_lasting_levers::session::Step}]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.session.Step.Insts.CoreMarkerCopy : core.marker.Copy session.Step := {
  cloneInst := session.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_levers::session::{impl core::marker::StructuralPartialEq for glaze_lasting_levers::session::Step}]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.session.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq session.Step := {
}

/-- [glaze_lasting_levers::session::{impl core::cmp::PartialEq<glaze_lasting_levers::session::Step> for glaze_lasting_levers::session::Step}::eq]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Step.Insts.CoreCmpPartialEqStep.eq
  (self : session.Step) (other : session.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_lasting_levers::session::{impl core::cmp::PartialEq<glaze_lasting_levers::session::Step> for glaze_lasting_levers::session::Step}]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.session.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq session.Step
  session.Step := {
  eq := session.Step.Insts.CoreCmpPartialEqStep.eq
}

/-- [glaze_lasting_levers::session::{impl core::cmp::Eq for glaze_lasting_levers::session::Step}::assert_fields_are_eq]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : session.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_levers::session::{impl core::cmp::Eq for glaze_lasting_levers::session::Step}]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.session.Step.Insts.CoreCmpEq : core.cmp.Eq session.Step := {
  partialEqInst := session.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := session.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting_levers::session::fields]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.fields
  (step : session.Step) (plan : session.Plan) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let c ← class.Class.constants plan.class
  let field ←
    match step with
    | session.Step.Listed =>
      do
      let i ←
        glaze_lasting_samples.samples.bytes
          glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus 
          c.rows
      let v ← moulin_core.pack.Vector.bytes i
      let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
      moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s
    | session.Step.Project =>
      do
      let v ← moulin_core.pack.Vector.integers c.rows c.z_bits
      let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
      moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s
    | session.Step.Early =>
      do
      let i ← session.CLAIMS + glaze_lasting_samples.params.TOSSED
      let i1 ← glaze_lasting.zq.bytes i
      let i2 ← i1 + 64#usize
      let i3 ← i2 + glaze_lasting.pairs.TAG
      let v ← moulin_core.pack.Vector.bytes i3
      let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
      moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ field ] : Array
      moulin_mpc.wire.Field 1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [glaze_lasting_levers::session::elements]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.elements
  (count : Std.Usize) (bits : Std.U32) : Result moulin_core.pack.Vector := do
  let i ← glaze_lasting_samples.params.DEGREE * count
  moulin_core.pack.Vector.integers i bits

/-- [glaze_lasting_levers::session::width]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.width (top : Std.Usize) : Result Std.U32 := do
  let i ← core.num.Usize.ilog2 top
  i + 1#u32

/-- [glaze_lasting_levers::session::ranked]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.ranked
  (count : Std.Usize) (signers : Std.Usize) (rank : Std.Usize) :
  Result Std.Usize
  := do
  let i ← count + signers
  let i1 ← i - 1#usize
  let i2 ← i1 - rank
  i2 / signers

/-- [glaze_lasting_levers::session::carry_bits]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.carry_bits (signers : Std.Usize) : Result Std.U32 := do
  let i ← glaze_lasting_samples.params.product_bits signers
  i - 43#u32

/-- [glaze_lasting_levers::session::sum_forms]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.sum_forms
  (plan : session.Plan) (signers : Std.Usize) :
  Result (Array moulin_core.pack.Vector 2#usize)
  := do
  let i ← session.Plan.bits plan
  let v ← session.elements plan.last i
  let i1 ← plan.samples - plan.last
  let i2 ← session.Plan.bits plan
  let i3 ← signers - 1#usize
  let i4 ← session.width i3
  let i5 ← i2 + i4
  let v1 ← session.elements i1 i5
  ok (Array.make 2#usize [ v, v1 ])

/-- [glaze_lasting_levers::session::quotient_form]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.quotient_form
  (plan : session.Plan) (signers : Std.Usize) (rank : Std.Usize) :
  Result moulin_core.pack.Vector
  := do
  let i ← session.ranked plan.last signers rank
  let i1 ← signers - 1#usize
  let i2 ← session.width i1
  session.elements i i2

/-- [glaze_lasting_levers::session::carry_form]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.carry_form
  (plan : session.Plan) (signers : Std.Usize) (rank : Std.Usize) :
  Result moulin_core.pack.Vector
  := do
  let i := alloc.vec.Vec.len plan.products
  let i1 ← session.ranked i signers rank
  let i2 ← session.width signers
  session.elements i1 i2

/-- [glaze_lasting_levers::session::sent_samples]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.sent_samples (plan : session.Plan) : Result Std.Usize := do
  let i ← session.Plan.bits plan
  let v ← session.elements plan.samples i
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_core.pack.len s

/-- [glaze_lasting_levers::session::summed]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.summed
  (plan : session.Plan) (signers : Std.Usize) : Result Std.Usize := do
  let a ← session.sum_forms plan signers
  let s ← lift (Array.to_slice a)
  moulin_core.pack.len s

/-- [glaze_lasting_levers::session::quotients]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.quotients
  (plan : session.Plan) (signers : Std.Usize) (rank : Std.Usize) :
  Result Std.Usize
  := do
  let v ← session.quotient_form plan signers rank
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_core.pack.len s

/-- [glaze_lasting_levers::session::sent_bits]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.sent_bits
  (plan : session.Plan) (signers : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len plan.products
  let i1 ← session.carry_bits signers
  let v ← session.elements i i1
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_core.pack.len s

/-- [glaze_lasting_levers::session::carries]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.carries
  (plan : session.Plan) (signers : Std.Usize) (rank : Std.Usize) :
  Result Std.Usize
  := do
  let v ← session.carry_form plan signers rank
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_core.pack.len s

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Adder}::new]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Adder.new
  (form : moulin_core.pack.Vector) : Result session.Adder := do
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 form.count
  ok { form, sums := v }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Adder}::take]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Adder.take_loop.body
  (values : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        values i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v i
    let i3 ← i2 + i1
    let v1 := index_mut_back i3
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Adder}::take]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Adder.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (values : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, v1) => session.Adder.take_loop.body values iter1 v1)
    (iter, v)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Adder}::take]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Adder.take
  (self : session.Adder) (bytes : Slice Std.U8) :
  Result (Bool × session.Adder)
  := do
  let i := Slice.len bytes
  let s ← lift (Array.to_slice (Array.make 1#usize [ self.form ]))
  let i1 ← moulin_core.pack.len s
  if i != i1
  then ok (false, self)
  else
    let values ← moulin_mpc.wire.read_long self.form bytes
    let i2 := alloc.vec.Vec.len values
    let v ←
      session.Adder.take_loop { start := 0#usize, «end» := i2 } self.sums
        values
    ok (true, { self with sums := v })

/-- [glaze_lasting_levers::session::by_rank]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.by_rank_loop0.body
  (values : Slice Std.U128) (signers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (alloc.vec.Vec Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U128))) (alloc.vec.Vec (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some e =>
    let i ← e % signers
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U128)) held i
    let i1 ← glaze_lasting_samples.params.DEGREE * e
    let i2 ← e + 1#usize
    let i3 ← glaze_lasting_samples.params.DEGREE * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U128) values { start := i1, «end» := i3 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU128 v s
    let held1 := index_mut_back v1
    ok (cont (iter1, held1))

/-- [glaze_lasting_levers::session::by_rank]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.by_rank_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U128)
  (signers : Std.Usize) (held : alloc.vec.Vec (alloc.vec.Vec Std.U128)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, held1) => session.by_rank_loop0.body values signers iter1
      held1)
    (iter, held)

/-- [glaze_lasting_levers::session::by_rank]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.by_rank_loop1.body
  (bits : Std.U32) (held : alloc.vec.Vec (alloc.vec.Vec Std.U128))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some rank =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U128)) held rank
    let i := alloc.vec.Vec.len v
    let v1 ← moulin_core.pack.Vector.integers i bits
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out rank
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U128)) held rank
    let s := alloc.vec.Vec.deref v3
    let v4 ← moulin_mpc.wire.write_long v1 v2 s
    let out1 := index_mut_back v4
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::session::by_rank]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.by_rank_loop1
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (held : alloc.vec.Vec (alloc.vec.Vec Std.U128))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => session.by_rank_loop1.body bits held iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::session::by_rank]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.by_rank
  (values : Slice Std.U128) (signers : Std.Usize) (bits : Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let held ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU128)
      (alloc.vec.Vec.new Std.U128) signers
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) signers
  let i := Slice.len values
  let i1 ← i / glaze_lasting_samples.params.DEGREE
  let held1 ←
    session.by_rank_loop0 { start := 0#usize, «end» := i1 } values signers held
  session.by_rank_loop1 { start := 0#usize, «end» := signers } bits held1 out

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Sums}::new]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Sums.new
  (plan : session.Plan) (signers : Std.Usize) : Result session.Sums := do
  let i ← session.Plan.bits plan
  let v ← session.elements plan.samples i
  let a ← session.Adder.new v
  let a1 ← session.sum_forms plan signers
  ok { adder := a, forms := a1, signers }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Sums}::take]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Sums.take
  (self : session.Sums) (bytes : Slice Std.U8) :
  Result (Bool × session.Sums)
  := do
  let (b, a) ← session.Adder.take self.adder bytes
  ok (b, { self with adder := a })

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Sums}::close]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Sums.close_loop.body
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec Std.U128) (quotients : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (alloc.vec.Vec Std.U128)) ((alloc.vec.Vec Std.U128) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, quotients))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) sums
        i1
    let i3 ← i2 >>> i
    let quotients1 ← alloc.vec.Vec.push quotients i3
    let i4 ← 1#u128 <<< i
    let i5 ← i4 - 1#u128
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        sums i1
    let i7 ← lift (i6 &&& i5)
    let sums1 := index_mut_back i7
    ok (cont (iter1, sums1, quotients1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Sums}::close]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Sums.close_loop
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U128)
  (i : Std.U32) (quotients : alloc.vec.Vec Std.U128) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, sums1, quotients1) => session.Sums.close_loop.body i iter1
      sums1 quotients1)
    (iter, sums, quotients)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Sums}::close]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Sums.close
  (self : session.Sums) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let cut ← Array.index_usize self.forms 0#usize
  let whole ← Array.index_usize self.forms 1#usize
  let quotients := alloc.vec.Vec.with_capacity Std.U128 cut.count
  let (sums, quotients1) ←
    session.Sums.close_loop { start := 0#usize, «end» := cut.count }
      self.adder.sums cut.bits quotients
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U128)
      sums { «end» := cut.count }
  let common ←
    moulin_core.pack.Vector.write_wide cut (alloc.vec.Vec.new Std.U8) s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U128) sums { start := cut.count }
  let common1 ← moulin_core.pack.Vector.write_wide whole common s1
  let s2 := alloc.vec.Vec.deref quotients1
  let i ← self.signers - 1#usize
  let i1 ← session.width i
  let v ← session.by_rank s2 self.signers i1
  ok (common1, v)

/-- [glaze_lasting_levers::session::carried]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.carried_loop.body
  (carries : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← Slice.index_usize carries i
    let i2 ← lift (UScalar.cast .U64 i1)
    let words1 ← alloc.vec.Vec.push words i2
    ok (cont (iter1, words1))

/-- [glaze_lasting_levers::session::carried]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.carried_loop
  (iter : core.ops.range.Range Std.Usize) (carries : Slice Std.U128)
  (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => session.carried_loop.body carries iter1 words1)
    (iter, words)

/-- [glaze_lasting_levers::session::carried]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.carried
  (carries : Slice Std.U128) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let i := Slice.len carries
  let words := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len carries
  let words1 ←
    session.carried_loop { start := 0#usize, «end» := i1 } carries words
  let s := alloc.vec.Vec.deref words1
  ring.carried s

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Carries}::new]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Carries.new
  (plan : session.Plan) (signers : Std.Usize) : Result session.Carries := do
  let i := alloc.vec.Vec.len plan.products
  let i1 ← session.carry_bits signers
  let v ← session.elements i i1
  let a ← session.Adder.new v
  ok { adder := a, signers }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Carries}::take]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Carries.take
  (self : session.Carries) (bytes : Slice Std.U8) :
  Result (Bool × session.Carries)
  := do
  let (b, a) ← session.Adder.take self.adder bytes
  ok (b, { self with adder := a })

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Carries}::close]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Carries.close_loop.body
  (bits : Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (carries : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carries)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        carries i1
    let i3 ← 2#u128 * i2
    let i4 ← lift (UScalar.cast .U128 i)
    let i5 ← i3 + i4
    let i6 ← 1#u128 <<< bits
    let i7 ← i5 + i6
    let i8 ← bits + 1#u32
    let i9 ← i7 >>> i8
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        carries i1
    let carries1 := index_mut_back i9
    ok (cont (iter1, carries1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Carries}::close]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Carries.close_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32) (i : Std.Usize)
  (carries : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, carries1) => session.Carries.close_loop.body bits i iter1
      carries1)
    (iter, carries)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Carries}::close]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Carries.close
  (self : session.Carries) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let i := alloc.vec.Vec.len self.adder.sums
  let carries ←
    session.Carries.close_loop { start := 0#usize, «end» := i }
      self.adder.form.bits self.signers self.adder.sums
  let s := alloc.vec.Vec.deref carries
  let v ← session.carried s
  let s1 := alloc.vec.Vec.deref carries
  let i1 ← session.width self.signers
  let v1 ← session.by_rank s1 self.signers i1
  ok (v, v1)

/-- [glaze_lasting_levers::session::opened]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.opened
  (listed : Slice Std.U8) (message : Slice Std.U8) (rows : Std.Usize)
  (h : Std.Usize) :
  Result (Option ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
    glaze_lasting_samples.samples.Counters))
  := do
  let cut ←
    glaze_lasting_samples.samples.bytes
      glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus h
  let o ←
    glaze_lasting_samples.samples.unpack
      glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus listed rows
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := cut }
    let o1 ←
      glaze_lasting_samples.samples.unpack
        glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s h
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (val2, _) ← alloc.vec.Vec.append Global val val1
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
          { start := cut }
      let i ← rows + h
      let o2 ← glaze_lasting_samples.samples.Counters.read s1 i
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        ok (some (val2, val3))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
          glaze_lasting_samples.samples.Counters) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
        glaze_lasting_samples.samples.Counters) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
      glaze_lasting_samples.samples.Counters) residual

/-- [glaze_lasting_levers::session::upload_context]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.upload_context
  (digest : Array Std.U8 64#usize) (listed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 117#u8, 112#u8, 108#u8, 111#u8,
        97#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice digest)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let x2 ← mldsa.keccak.Xof.absorb_string x1 listed
  mldsa.keccak.Xof.digest64 x2

/-- [glaze_lasting_levers::session::padded]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.padded_loop.body
  (each : Std.Usize) («from» : Std.Usize) (count : Std.Usize)
  (zero : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (iter : core.ops.range.Range Std.Usize) (pads : Slice glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq)) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pads)
  | some x =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) zero
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v x
    let i ← x / count
    let i1 ← each * i
    let i2 ← i1 + «from»
    let i3 ← x % count
    let i4 ← i2 + i3
    let s ← Slice.update pads i4 z
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::session::padded]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.padded_loop
  (iter : core.ops.range.Range Std.Usize) (pads : Slice glaze_lasting.zq.Zq)
  (each : Std.Usize) («from» : Std.Usize) (count : Std.Usize)
  (zero : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, pads1) => session.padded_loop.body each «from» count zero
      iter1 pads1)
    (iter, pads)

/-- [glaze_lasting_levers::session::padded]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.padded
  (pairs : glaze_lasting.pairs.Pairs) (label : Str)
  (sid : Array Std.U8 64#usize) (a : Array Std.Usize 3#usize)
  (pads : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  let each ← Array.index_usize a 0#usize
  let «from» ← Array.index_usize a 1#usize
  let count ← Array.index_usize a 2#usize
  let i ← glaze_lasting.pairs.Pairs.len pairs
  let i1 ← i * count
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i1
  let zero ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) zero
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← glaze_lasting.pairs.Pairs.add_zero_q pairs label s1 s2
  let v2 := deref_mut_back1 s3
  let zero1 := deref_mut_back v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) zero1
  let i2 := alloc.vec.Vec.len v3
  session.padded_loop { start := 0#usize, «end» := i2 } pads each «from» count
    zero1

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Early}::fresh]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Early.fresh
  (self : session.Early) (l : Std.Usize) (places : Slice glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      glaze_lasting.zq.Zq)) self.chi l
  let rows := alloc.vec.Vec.len v
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      glaze_lasting.zq.Zq)) self.chi l
  let s := alloc.vec.Vec.deref v1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_lasting.zq.Zq) places { «end» := rows }
  let z ← glaze_lasting.zq.dot s s1
  let s2 := alloc.vec.Vec.deref self.beta
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_lasting.zq.Zq)
      places { start := rows }
  let z1 ← check.joined s2 s3 l
  glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Early}::claim]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Early.claim
  (self : session.Early) (l : Std.Usize) (places : Slice glaze_lasting.zq.Zq)
  (weight : glaze_lasting.zq.Zq) (lasting : Slice glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  let z ← session.Early.fresh self l places
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      glaze_lasting.zq.Zq)) self.lasting l
  let s := alloc.vec.Vec.deref v
  let z1 ← glaze_lasting.zq.dot s lasting
  let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul weight z1
  glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z z2

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Macs}::new]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Macs.new
  (columns : glaze_lasting_samples.samples.Table glaze_lasting.zq.Zq) :
  Result session.Macs
  := do
  let s ← glaze_lasting_samples.samples.join_q columns
  ok { columns := (some columns), joined := s }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::turn]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.turn
  (self : session.Session) (stage : Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    session.Session)
  := do
  let r ←
    glaze_lasting.error.check glaze_lasting.error.Abort.State (self.stage =
      stage)
  ok (r, { self with stage := session.ENDED })

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::label]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.label
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (prover : Std.Usize) :
  Result glaze_lasting_samples.inner.Label
  := do
  ok
    {
      setup := loaded.store.sid,
      prover,
      run := self.sid,
      «using» := glaze_lasting_samples.inner.Use.Upload
    }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::commit]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.commit_loop.body
  (p : glaze_lasting.pairs.Pairs)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (f : glaze_lasting_samples.params.Form)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (v1 : alloc.vec.Vec glaze_lasting_samples.samples.Toward)
  (v2 : alloc.vec.Vec glaze_lasting_samples.samples.On)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (i2 : Std.U32) (b : Bool) (z1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (l : glaze_lasting.ext.Load) (draws : glaze_lasting.draws.Draws)
  (others : alloc.vec.Vec Std.Usize) (h : Std.Usize) (rows : Std.Usize)
  (vectors : glaze_lasting_samples.inner.Vectors)
  (own : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (context : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec session.Macs) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    session.Macs) × (alloc.vec.Vec Std.U8)) (glaze_lasting.pairs.Pairs ×
    (alloc.vec.Vec session.Macs) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, v3, out))
  | some k =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let partner ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.set i3
    let i4 ← k * h
    let «at» ← rows + i4
    let i5 ← 1#usize + partner
    let c ← glaze_lasting_samples.params.ERROR
    let noise ← glaze_lasting.draws.Draws.chain draws (Rust.toStr "er") i5 c h
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) own
    let i6 ← «at» + h
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_mpc.ring.int192.I192) v4 { start := «at», «end» := i6 }
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) v k
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s5
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        glaze_lasting.zq.Zq) v5 { start := rows }
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) noise
    let s7 := alloc.vec.Vec.deref v6
    let sent ←
      glaze_lasting_samples.samples.commit
        glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s4 s6 s7
    let i7 ← rows + h
    let v7 := alloc.vec.Vec.with_capacity moulin_mpc.ring.int192.I192 i7
    let rests ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v7
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s3
    let s8 := alloc.vec.Vec.deref v8
    let rests1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes rests s8
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.rests
    let s9 := alloc.vec.Vec.deref v9
    let rests2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes rests1 s9
    let (t, _) ←
      glaze_lasting_samples.store.Loaded.toward
        {
          store :=
            {
              form := f,
              key := a,
              party := i,
              threshold := i1,
              «name» := a1,
              sid := a2,
              share := s,
              own := s1,
              provers := v1,
              verifiers := v2,
              own_key := z
            },
          hat := s2,
          marks := i2,
          owed := b,
          keys := z1,
          load := l
        } partner
    let v10 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) t.long
    let s10 := alloc.vec.Vec.deref v10
    let s11 ←
      lift (Array.to_slice
        (Array.make 2#usize [
          ({ first := 0#usize, count := rows } :
          glaze_lasting_samples.inner.Part), ({ first := «at», count := h } :
          glaze_lasting_samples.inner.Part)
          ]))
    let v11 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) rests2
    let s12 := alloc.vec.Vec.deref v11
    let (counters, tags) ←
      glaze_lasting_samples.samples.tags
        glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s10 vectors
        s11 s12 draws (Rust.toStr "dt") partner
    let v12 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.samples
    let s13 := alloc.vec.Vec.deref v12
    ct.open_slice moulin_mpc.ring.int192.I192.Insts.CoreMarkerCopy s13
    let v13 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.samples
    let s14 := alloc.vec.Vec.deref v13
    let message ←
      glaze_lasting_samples.samples.pack
        glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s14
        (alloc.vec.Vec.new Std.U8)
    let message1 ←
      glaze_lasting_samples.samples.Counters.write counters message
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s15 ← lift (Array.to_slice context)
    let s16 := alloc.vec.Vec.deref message1
    let tagged ←
      glaze_lasting.pairs.Pairs.hand p i8 session.UPLOAD s15 s16
        (alloc.vec.Vec.new Std.U8)
    let s17 := alloc.vec.Vec.deref tagged
    let out1 ← glaze_lasting_samples.beside.put s17 out
    let m ← session.Macs.new tags
    let v14 ← alloc.vec.Vec.push v3 m
    ok (cont (iter1, v14, out1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::commit]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.commit_loop
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v1 : alloc.vec.Vec session.Macs)
  (f : glaze_lasting_samples.params.Form) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (i1 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (v2 : alloc.vec.Vec glaze_lasting_samples.samples.Toward)
  (v3 : alloc.vec.Vec glaze_lasting_samples.samples.On)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (i2 : Std.U32) (b : Bool) (z1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (l : glaze_lasting.ext.Load) (draws : glaze_lasting.draws.Draws)
  (others : alloc.vec.Vec Std.Usize) (h : Std.Usize) (rows : Std.Usize)
  (vectors : glaze_lasting_samples.inner.Vectors)
  (own : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (context : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (glaze_lasting.pairs.Pairs × (alloc.vec.Vec session.Macs) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v4, out1) => session.Session.commit_loop.body p v f a i i1 a1
      a2 s s1 v2 v3 z s2 i2 b z1 l draws others h rows vectors own s3 context
      iter1 v4 out1)
    (iter, v1, out)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::commit]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.commit
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (digest : Array Std.U8 64#usize) (draws : glaze_lasting.draws.Draws) :
  Result (((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) × session.Session)
  := do
  let others ← session.Session.others self
  let h ← session.Plan.handed self.plan
  let i ← glaze_lasting.pairs.Pairs.party self.pairs
  let label ← session.Session.label self loaded i
  let rows ← session.Plan.rows self.plan
  let f ← glaze_lasting_samples.store.Loaded.form loaded
  let i1 ← glaze_lasting_samples.params.Form.impl.own f
  let i2 := alloc.vec.Vec.len others
  let i3 ← i2 * h
  let i4 ← rows + i3
  let vectors ← glaze_lasting_samples.inner.Vectors.new label i1 0#usize i4
  let p ← glaze_lasting_samples.inner.Vectors.impl.all vectors
  let s ← lift (Array.to_slice (Array.make 1#usize [ p ]))
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) loaded.store.own
  let s1 := alloc.vec.Vec.deref v
  let own ← glaze_lasting_samples.inner.inner vectors s s1
  let c ← glaze_lasting_samples.params.ERROR
  let noise ← glaze_lasting.draws.Draws.chain draws (Rust.toStr "er") 0#usize c rows
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) own
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_mpc.ring.int192.I192) v1 { «end» := rows }
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
      self.held 0#usize
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s3
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_lasting.zq.Zq) v2 { «end» := rows }
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) noise
  let s5 := alloc.vec.Vec.deref v3
  let first ←
    glaze_lasting_samples.samples.commit
      glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s2 s4 s5
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) first.samples
  let s6 := alloc.vec.Vec.deref v4
  ct.open_slice moulin_mpc.ring.int192.I192.Insts.CoreMarkerCopy s6
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) first.samples
  let s7 := alloc.vec.Vec.deref v5
  let listed ←
    glaze_lasting_samples.samples.pack
      glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s7
      (alloc.vec.Vec.new Std.U8)
  let s8 := alloc.vec.Vec.deref listed
  let context ← session.upload_context digest s8
  let i5 := alloc.vec.Vec.len others
  let (p1, v6, out) ←
    session.Session.commit_loop { start := 0#usize, «end» := i5 } self.pairs
      self.held self.tags loaded.store.form loaded.store.key loaded.store.party
      loaded.store.threshold loaded.store.name loaded.store.sid
      loaded.store.share loaded.store.own loaded.store.provers
      loaded.store.verifiers loaded.store.own_key loaded.hat loaded.marks
      loaded.owed loaded.keys loaded.load draws others h rows vectors own
      first.rests context (alloc.vec.Vec.new Std.U8)
  let s9 := alloc.vec.Vec.deref out
  ct.open_slice core.marker.CopyU8 s9
  ok ((listed, out), { self with pairs := p1, tags := v6 })

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sample]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.sample_loop0.body
  (weight : glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v i
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z weight
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 i
    let v2 := index_mut_back z1
    let s1 := deref_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sample]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.sample_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (weight : glaze_lasting.zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, s1) => session.Session.sample_loop0.body weight iter1 s1)
    (iter, s)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sample]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.sample_loop1_loop0.body
  (i : Std.U32)
  (padded : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (j : Std.Usize)
  (noise : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (sent : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128)) ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, sent))
  | some i1 =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) padded
    let i2 ← glaze_lasting_samples.params.DEGREE * j
    let i3 ← i2 + i1
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v i3
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) noise
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 i1
    let z1 ← glaze_lasting.zq.Zq.from_big i4
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
    let sa ← glaze_lasting.zq.Zq.value z2
    let i5 ← Array.index_usize sa 0#usize
    let i6 ← 1#u64 <<< i
    let i7 ← i6 - 1#u64
    let i8 ← lift (i5 &&& i7)
    let i9 ← lift (UScalar.hcast .I64 i8)
    let i10 ← i - 1#u32
    let i11 ← 1#i64 <<< i10
    let res ← lift (core.num.I64.wrapping_sub i9 i11)
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) noise
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v2 i1
    let i13 ← moulin_mpc.ring.int192.I192.low_i64 i12
    let i14 ← lift (core.num.I64.wrapping_sub i13 res)
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let i15 ← glaze_lasting_samples.params.DEGREE * j
    let i16 ← i15 + i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v3 i16
    let i17 ← moulin_mpc.ring.int192.I192.shr sa i
    let i18 ← moulin_mpc.ring.int192.I192.low_i128 i17
    let i19 ← glaze_lasting_samples.params.DEGREE * j
    let i20 ← i19 + i1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        sent i20
    let i21 ← lift (IScalar.hcast .U128 i18)
    let sent1 := index_mut_back1 i21
    let v4 := index_mut_back i14
    let s1 := deref_mut_back v4
    ok (cont (iter1, s1, sent1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sample]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.sample_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (i : Std.U32)
  (padded : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : alloc.vec.Vec Std.U128) (j : Std.Usize)
  (noise : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128))
  := do
  loop
    (fun (iter1, s1, sent1) => session.Session.sample_loop1_loop0.body i padded
      j noise iter1 s1 sent1)
    (iter, s, sent)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sample]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.sample_loop1.body
  (draws : glaze_lasting.draws.Draws) (c : class.Constants)
  (padded : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (sent : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128)) ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, sent))
  | some j =>
    let noise ←
      glaze_lasting.draws.Draws.chain draws (Rust.toStr "nz") j c.noise
        glaze_lasting_samples.params.DEGREE
    let (s1, sent1) ←
      session.Session.sample_loop1_loop0
        { start := 0#usize, «end» := glaze_lasting_samples.params.DEGREE } s
        c.cut padded sent j noise
    ok (cont (iter1, s1, sent1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sample]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.sample_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (draws : glaze_lasting.draws.Draws) (c : class.Constants)
  (padded : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : alloc.vec.Vec Std.U128) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128))
  := do
  loop
    (fun (iter1, s1, sent1) => session.Session.sample_loop1.body draws c padded
      iter1 s1 sent1)
    (iter, s, sent)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sample]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.sample
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (draws : glaze_lasting.draws.Draws) :
  Result ((alloc.vec.Vec Std.U8) × session.Session)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.phase
  let n := alloc.vec.Vec.len v
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_lasting.zq.Zq) self.weights self.pairs.place
  let c ← session.Session.constants self
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) loaded.hat
  let f ← glaze_lasting_samples.store.Loaded.form loaded
  let i ← glaze_lasting_samples.params.Form.keyed f
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_lasting.zq.Zq) v1 { «end» := i }
  let s1 ← ring.Vectors.inner self.vectors s
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 ← ring.backward s2
  let v3 := deref_mut_back1 s3
  let s4 := deref_mut_back v3
  let s5 ←
    session.Session.sample_loop0 { start := 0#usize, «end» := n } s4 weight
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s5
  let s6 := alloc.vec.Vec.deref v4
  let v5 ← alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone s6
  let padded ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v5
  let sent ← alloc.vec.from_elem core.clone.CloneU128 0#u128 n
  let s7 ← lift (Array.to_slice self.sid)
  let s8 ← lift (Array.to_slice (Array.make 1#usize [ s7 ]))
  let (v6, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) padded
  let (s9, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
  let s10 ←
    glaze_lasting.pairs.Pairs.add_zero_q self.pairs (Rust.toStr
      "glaze-lasting/sample") s8 s9
  let i1 ← n / glaze_lasting_samples.params.DEGREE
  let v7 := deref_mut_back3 s10
  let padded1 := deref_mut_back2 v7
  let (s11, sent1) ←
    session.Session.sample_loop1 { start := 0#usize, «end» := i1 } self.phase
      draws c padded1 sent
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s11
  let s12 := alloc.vec.Vec.deref v8
  let s13 ← ring.slots s12
  let s14 := alloc.vec.Vec.deref sent1
  ct.open_slice core.marker.CopyU128 s14
  let i2 ← session.Plan.bits self.plan
  let v9 ← session.elements self.plan.samples i2
  let s15 := alloc.vec.Vec.deref sent1
  let out ←
    moulin_core.pack.Vector.write_wide v9 (alloc.vec.Vec.new Std.U8) s15
  ok (out, { self with keyed := s5, phase := s11, slots := s13 })

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::sent]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.sent
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (digest : Array Std.U8 64#usize) (draws : glaze_lasting.draws.Draws) :
  Result (session.Session × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8))
  := do
  let (sampled, self1) ← session.Session.sample self loaded draws
  let ((listed, beside), self2) ←
    session.Session.commit self1 loaded digest draws
  ok ({ self2 with draws := (some draws) }, listed, sampled, beside)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.hold_loop0_loop0.body
  (group : Std.Usize)
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) g
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v l
    let i1 ← glaze_lasting.draws.near i moulin_core.field.Fp.ZERO
    let z ← glaze_lasting.zq.Zq.from_big i1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) masks
    let i2 ← session.LANES * group
    let i3 ← i2 + l
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 i3
    let v2 := index_mut_back z
    let masks1 := deref_mut_back v2
    ok (cont (iter1, masks1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.hold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (group : Std.Usize)
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, masks1) => session.Session.hold_loop0_loop0.body group g iter1
      masks1)
    (iter, masks)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.hold_loop0.body
  (p : glaze_lasting.pairs.Pairs) (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i4 : Std.U64)
  (draws : glaze_lasting.draws.Draws) (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done masks)
  | some group =>
    let c1 ←
      session.Session.constants
        {
          pairs := p,
          plan :=
            {
              «class» := c,
              samples := i,
              products := v,
              last := i1,
              groups := i2
            },
          load := l,
          sid := a,
          weighed := a1,
          stage := i3,
          draws := o,
          vectors := v1,
          weights := v2,
          keyed := s,
          rest := s1,
          ct := v3,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v4,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v5,
          tags := v6,
          keys := v7,
          verdict := s7,
          spent := i4
        }
    let g ←
      glaze_lasting.draws.Draws.chain draws (Rust.toStr "g") group c1.lane
        session.LANES
    let masks1 ←
      session.Session.hold_loop0_loop0
        { start := 0#usize, «end» := session.LANES } masks group g
    ok (cont (iter1, masks1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.hold_loop0
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i4 : Std.U64)
  (draws : glaze_lasting.draws.Draws)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, masks1) => session.Session.hold_loop0.body p c i v i1 i2 l a
      a1 i3 o v1 v2 s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 v5 v6 v7 s7 i4 draws iter1
      masks1)
    (iter, masks)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop body 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.hold_loop1_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some r =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v r
    let z ← glaze_lasting.zq.Zq.from_big i
    let values1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes values z
    ok (cont (iter1, values1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.hold_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, values1) => session.Session.hold_loop1_loop0.body s iter1
      values1)
    (iter, values)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop body 5:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.hold_loop1_loop1_loop0.body
  (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (group : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) values
    let i3 ←
      session.Plan.first
        { «class» := c, samples := i, products := v, last := i1, groups := i2 }
        group
    let i4 ← i3 + l
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 i4
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) masks
    let i5 ← session.LANES * group
    let i6 ← i5 + l
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v2 i6
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z1
    let v3 := index_mut_back z2
    let values1 := deref_mut_back v3
    ok (cont (iter1, values1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop 5:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.hold_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (group : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, values1) => session.Session.hold_loop1_loop1_loop0.body c i v
      i1 i2 masks group iter1 values1)
    (iter, values)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop body 4:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.hold_loop1_loop1.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (c : class.Class) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 2#usize)) (i2 : Std.Usize)
  (i3 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i4 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v2 : ring.Vectors)
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v5 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v6 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v7 : alloc.vec.Vec session.Macs)
  (v8 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i5 : Std.U64)
  (others : alloc.vec.Vec Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done values)
  | some group =>
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s8 ←
      session.Session.toward
        {
          pairs := { set := v, place := i, keys := z },
          plan :=
            {
              «class» := c,
              samples := i1,
              products := v1,
              last := i2,
              groups := i3
            },
          load := l,
          sid := a,
          weighed := a1,
          stage := i4,
          draws := o,
          vectors := v2,
          weights := v3,
          keyed := s,
          rest := s1,
          ct := v4,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v5,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v6,
          tags := v7,
          keys := v8,
          verdict := s7,
          spent := i5
        } i6 group
    let values1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes values s8
    let values2 ←
      session.Session.hold_loop1_loop1_loop0
        { start := 0#usize, «end» := session.LANES } c i1 v1 i2 i3 masks
        values1 group
    ok (cont (iter1, values2))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop 4:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.hold_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (c : class.Class) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 2#usize)) (i2 : Std.Usize)
  (i3 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i4 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v2 : ring.Vectors)
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v5 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v6 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v7 : alloc.vec.Vec session.Macs)
  (v8 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i5 : Std.U64)
  (others : alloc.vec.Vec Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (k : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, values1) => session.Session.hold_loop1_loop1.body v i z c i1
      v1 i2 i3 l a a1 i4 o v2 v3 s s1 v4 s2 s3 s4 s5 v5 o1 o2 s6 v6 v7 v8 s7 i5
      others masks k iter1 values1)
    (iter, values)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.hold_loop1.body
  (p : glaze_lasting.pairs.Pairs) (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec session.Macs) (v6 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i4 : Std.U64)
  (draws : glaze_lasting.draws.Draws) (others : alloc.vec.Vec Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (iter : core.ops.range.Range Std.Usize)
  (v7 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))))
    (glaze_lasting.pairs.Pairs × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)))))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (p, v7))
  | some k =>
    let i5 ←
      session.Plan.first
        { «class» := c, samples := i, products := v, last := i1, groups := i2 }
        i2
    let v8 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i5
    let values ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v8
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s5
    let i6 := alloc.vec.Vec.len v9
    let values1 ←
      session.Session.hold_loop1_loop0 { start := 0#usize, «end» := i6 } s5
        values
    let v10 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s6
    let i7 ←
      session.Plan.pads
        { «class» := c, samples := i, products := v, last := i1, groups := i2 }
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let i9 ← i7 * i8
    let s8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        glaze_lasting.zq.Zq) v10 { start := i9 }
    let i10 ← 2#usize * session.CLAIMS
    let s9 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice glaze_lasting.zq.Zq) s8
        { «end» := i10 }
    let values2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes values1 s9
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.set i11
    let s10 ←
      glaze_lasting.draws.Draws.uniform_q draws (Rust.toStr "cm") i12
        glaze_lasting_samples.params.TOSSED
    let v11 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s10
    let s11 := alloc.vec.Vec.deref v11
    let values3 ←
      moulin_core.secret.SecretVec.extend_from_slice
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes values2 s11
    let values4 ←
      session.Session.hold_loop1_loop1 { start := 0#usize, «end» := i2 } 
        p.set p.place p.keys c i v i1 i2 l a a1 i3 o v1 v2 s s1 v3 s2 s3 s4 s5
        v4 o1 o2 s6 v7 v5 v6 s7 i4 others masks k values3
    let v12 ← alloc.vec.Vec.push v7 values4
    ok (cont (iter1, v12))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.hold_loop1
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i4 : Std.U64)
  (draws : glaze_lasting.draws.Draws) (others : alloc.vec.Vec Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (glaze_lasting.pairs.Pairs × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  loop
    (fun (iter1, v8) => session.Session.hold_loop1.body p c i v i1 i2 l a a1 i3
      o v1 v2 s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 v6 v7 s7 i4 draws others masks
      iter1 v8)
    (iter, v5)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::hold]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.hold
  (self : session.Session) (draws : glaze_lasting.draws.Draws) :
  Result session.Session
  := do
  let others ← session.Session.others self
  let i ← session.LANES * self.plan.groups
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i
  let masks ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let masks1 ←
    session.Session.hold_loop0 { start := 0#usize, «end» := self.plan.groups }
      self.pairs self.plan.class self.plan.samples self.plan.products
      self.plan.last self.plan.groups self.load self.sid self.weighed
      self.stage self.draws self.vectors self.weights self.keyed self.rest
      self.ct self.phase self.slots self.products self.y self.z self.matrix
      self.early self.pads self.held self.tags self.keys self.verdict
      self.spent draws masks
  let i1 := alloc.vec.Vec.len others
  let (p, v1) ←
    session.Session.hold_loop1 { start := 0#usize, «end» := i1 } self.pairs
      self.plan.class self.plan.samples self.plan.products self.plan.last
      self.plan.groups self.load self.sid self.weighed self.stage self.draws
      self.vectors self.weights self.keyed self.rest self.ct self.phase
      self.slots self.products self.y self.z self.matrix self.early self.pads
      self.held self.tags self.keys self.verdict self.spent draws others masks1
  ok { self with pairs := p, held := v1 }

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::begun]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.begun_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some place =>
    let s := alloc.vec.Vec.deref v
    let z ← glaze_lasting.zq.lagrange s place 0#i64
    let weights1 ← alloc.vec.Vec.push weights z
    ok (cont (iter1, weights1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::begun]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.begun_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, weights1) => session.Session.begun_loop.body v iter1 weights1)
    (iter, weights)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::begun]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.begun
  (loaded : glaze_lasting_samples.store.Loaded)
  (pairs : glaze_lasting.pairs.Pairs) (plan : session.Plan)
  (sid : Array Std.U8 64#usize) (draws : glaze_lasting.draws.Draws) :
  Result (core.result.Result session.Session glaze_lasting.error.Abort)
  := do
  let signers ← glaze_lasting.pairs.Pairs.len pairs
  let c ← class.Class.constants plan.class
  let sized : Bool ←
    if loaded.store.threshold <= signers
    then ok (signers <= glaze_lasting_samples.params.MOST_PARTIES)
    else ok false
  let b ← session.Plan.fits plan
  let b1 : Bool ←
    if b
    then
      if sized
      then
        do
        let i ← glaze_lasting.pairs.Pairs.party pairs
        ok (i = loaded.store.party)
      else ok false
    else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let l ← glaze_lasting_samples.store.Loaded.load_name loaded
    let s := alloc.vec.Vec.deref pairs.set
    let r1 ← glaze_lasting_samples.store.Loaded.admits loaded l s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let weights := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq signers
      let weights1 ←
        session.Session.begun_loop { start := 0#usize, «end» := signers }
          pairs.set weights
      let i ← session.Plan.pads plan
      let i1 ← signers * i
      let v ←
        alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
          glaze_lasting.zq.Zq.ZERO i1
      let pads ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
      let each ← session.Plan.pads plan
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) pads
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ←
        session.padded pairs (Rust.toStr "glaze-levers/early-first") sid
          (Array.make 3#usize [ each, 0#usize, session.CLAIMS ]) s1
      let v2 := deref_mut_back1 s2
      let pads1 := deref_mut_back v2
      let (v3, deref_mut_back2) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) pads1
      let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
      let s4 ←
        session.padded pairs (Rust.toStr "glaze-levers/early-second") sid
          (Array.make 3#usize [ each, session.CLAIMS, session.CLAIMS ]) s3
      let i2 ← 2#usize * session.CLAIMS
      let i3 ← 2#usize * session.CLAIMS
      let i4 ← each - i3
      let v4 := deref_mut_back3 s4
      let pads2 := deref_mut_back2 v4
      let (v5, deref_mut_back4) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) pads2
      let (s5, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v5)
      let s6 ←
        session.padded pairs (Rust.toStr "glaze-levers/toward") sid
          (Array.make 3#usize [ each, i2, i4 ]) s5
      let a ← glaze_lasting_samples.store.Loaded.name loaded
      let f ← glaze_lasting_samples.store.Loaded.form loaded
      let i5 ← glaze_lasting_samples.params.Form.impl.rank f
      let v6 ← ring.Vectors.new a plan.class sid plan.samples i5
      let s7 ←
        glaze_lasting.draws.Draws.chain draws (Rust.toStr "y") 0#usize c.projection
          c.rows
      let l1 ← glaze_lasting_samples.store.Loaded.load_name loaded
      let a1 := Array.repeat 64#usize 0#u8
      let s8 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          glaze_lasting.zq.Zq)
      let s9 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          glaze_lasting.zq.Zq)
      let i6 ← glaze_lasting_samples.params.DEGREE * plan.samples
      let v7 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i6
      let s10 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) v7
      let s11 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fp)
      let s12 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fp)
      let v8 :=
        alloc.vec.Vec.with_capacity (moulin_core.secret.Secret (alloc.vec.Vec
          glaze_lasting.zq.Zq)) signers
      let v9 := alloc.vec.Vec.with_capacity session.Macs signers
      let v10 := alloc.vec.Vec.with_capacity session.Macs signers
      let a2 := Array.repeat 2#usize 0#u64
      let s13 ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
          a2
      let v11 := deref_mut_back5 s6
      let pads3 := deref_mut_back4 v11
      let s14 ←
        session.Session.hold
          {
            pairs,
            plan,
            load := l1,
            sid,
            weighed := a1,
            stage := 1#u8,
            draws := none,
            vectors := v6,
            weights := weights1,
            keyed := s8,
            rest := s9,
            ct := (alloc.vec.Vec.new glaze_lasting.zq.Zq),
            phase := s10,
            slots := s11,
            products := s12,
            y := s7,
            z := (alloc.vec.Vec.new Std.I128),
            matrix := none,
            early := none,
            pads := pads3,
            held := v8,
            tags := v9,
            keys := v10,
            verdict := s13,
            spent := 0#u64
          } draws
      ok (core.result.Result.Ok s14)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Session (core.convert.FromSame glaze_lasting.error.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.Session (core.convert.FromSame glaze_lasting.error.Abort)
      residual

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::upload]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.upload
  (loaded : glaze_lasting_samples.store.Loaded)
  (pairs : glaze_lasting.pairs.Pairs) (plan : session.Plan)
  (sid : Array Std.U8 64#usize) (digest : Array Std.U8 64#usize)
  (draws : glaze_lasting.draws.Draws) :
  Result (core.result.Result (session.Session × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) glaze_lasting.error.Abort)
  := do
  let r ← session.Session.begun loaded pairs plan sid draws
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t ← session.Session.sent val loaded digest draws
    ok (core.result.Result.Ok t)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Session × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
      (alloc.vec.Vec Std.U8)) (core.convert.FromSame glaze_lasting.error.Abort)
      residual

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::slots]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.impl.slots
  (self : session.Session) : Result (Slice moulin_core.field.Fp) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.slots
  ok (alloc.vec.Vec.deref v)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::received]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.received_loop0.body
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize)) (cut : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (long : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some k =>
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans k
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans k
    let i2 ← i - i1
    let i3 ← cut + glaze_lasting.pairs.TAG
    ok (cont (iter1, long && (i2 >= i3)))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::received]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.received_loop0
  (iter : core.ops.range.Range Std.Usize)
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize)) (cut : Std.Usize)
  (long : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, long1) => session.Session.received_loop0.body spans cut iter1
      long1)
    (iter, long)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::received]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.received_loop1.body
  (p : glaze_lasting.pairs.Pairs) (p1 : session.Plan)
  (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v : ring.Vectors)
  (v1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v5 : alloc.vec.Vec session.Macs)
  (v6 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i1 : Std.U64)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) (beside : Slice Std.U8) (others : alloc.vec.Vec Std.Usize)
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (tagged : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done tagged)
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s8 ← moulin_mpc.channel.Landed.entry landed «at» i2
    let context ← session.upload_context before s8
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let (i4, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans k
    let (_, i5) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans k
    let s9 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) beside { start := i4, «end» := i5 }
    let b ←
      session.Session.tagged
        {
          pairs := p,
          plan := p1,
          load := l,
          sid := a,
          weighed := a1,
          stage := i,
          draws := o,
          vectors := v,
          weights := v1,
          keyed := s,
          rest := s1,
          ct := v2,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v3,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v4,
          tags := v5,
          keys := v6,
          verdict := s7,
          spent := i1
        } i3 session.UPLOAD context s9
    ok (cont (iter1, tagged && b))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::received]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.received_loop1
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (p1 : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v : ring.Vectors)
  (v1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v5 : alloc.vec.Vec session.Macs)
  (v6 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i1 : Std.U64)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) (beside : Slice Std.U8) (others : alloc.vec.Vec Std.Usize)
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize)) (tagged : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, tagged1) => session.Session.received_loop1.body p p1 l a a1 i
      o v v1 s s1 v2 s2 s3 s4 s5 v3 o1 o2 s6 v4 v5 v6 s7 i1 before landed «at»
      beside others spans iter1 tagged1)
    (iter, tagged)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::received]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.received_loop2.body
  (landed : moulin_mpc.channel.Landed) («at» : Std.Usize)
  (beside : Slice Std.U8) (others : alloc.vec.Vec Std.Usize) (h : Std.Usize)
  (rows : Std.Usize) (spans : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
  glaze_lasting_samples.samples.Counters)) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
    glaze_lasting_samples.samples.Counters)) × Bool) ((alloc.vec.Vec
    ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
    glaze_lasting_samples.samples.Counters)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fits))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s ← moulin_mpc.channel.Landed.entry landed «at» i
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans k
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans k
    let i3 ← i2 - glaze_lasting.pairs.TAG
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) beside { start := i1, «end» := i3 }
    let o1 ← session.opened s s1 rows h
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some read =>
      let out1 ← alloc.vec.Vec.push out read
      ok (cont (iter1, out1, fits))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::received]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.received_loop2
  (iter : core.ops.range.Range Std.Usize) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) (beside : Slice Std.U8) (others : alloc.vec.Vec Std.Usize)
  (h : Std.Usize) (rows : Std.Usize)
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
  glaze_lasting_samples.samples.Counters)) (fits : Bool) :
  Result ((alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
    glaze_lasting_samples.samples.Counters)) × Bool)
  := do
  loop
    (fun (iter1, out1, fits1) => session.Session.received_loop2.body landed
      «at» beside others h rows spans iter1 out1 fits1)
    (iter, out, fits)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::received]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.received
  (self : session.Session) (before : Array Std.U8 64#usize)
  (landed : moulin_mpc.channel.Landed) («at» : Std.Usize)
  (beside : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec ((alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × glaze_lasting_samples.samples.Counters))
    glaze_lasting.error.Abort)
  := do
  let others ← session.Session.others self
  let h ← session.Plan.handed self.plan
  let rows ← session.Plan.rows self.plan
  let i := alloc.vec.Vec.len others
  let o ← glaze_lasting_samples.beside.spans beside i
  let r ← core.option.Option.ok_or o glaze_lasting.error.Abort.Form
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let cut ←
      glaze_lasting_samples.samples.bytes
        glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus h
    let i1 := alloc.vec.Vec.len others
    let long ←
      session.Session.received_loop0 { start := 0#usize, «end» := i1 } val cut
        true
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form long
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 := alloc.vec.Vec.len others
      let tagged ←
        session.Session.received_loop1 { start := 0#usize, «end» := i2 }
          self.pairs self.plan self.load self.sid self.weighed self.stage
          self.draws self.vectors self.weights self.keyed self.rest self.ct
          self.phase self.slots self.products self.y self.z self.matrix
          self.early self.pads self.held self.tags self.keys self.verdict
          self.spent before landed «at» beside others val true
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Tag tagged
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 := alloc.vec.Vec.len others
        let out :=
          alloc.vec.Vec.with_capacity ((alloc.vec.Vec
            moulin_mpc.ring.int192.I192) ×
            glaze_lasting_samples.samples.Counters) i3
        let i4 := alloc.vec.Vec.len others
        let (out1, fits) ←
          session.Session.received_loop2 { start := 0#usize, «end» := i4 }
            landed «at» beside others h rows val out true
        let r3 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form fits
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok out1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
            glaze_lasting_samples.samples.Counters)) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
          glaze_lasting_samples.samples.Counters)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
        glaze_lasting_samples.samples.Counters)) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
      glaze_lasting_samples.samples.Counters)) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::own_rank]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.own_rank_loop.body
  (bound : Std.Usize) (values : alloc.vec.Vec Std.U128)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        values i
    let i2 ← lift (UScalar.cast .U128 bound)
    ok (cont (iter1, fits && (i1 < i2)))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::own_rank]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.own_rank_loop
  (iter : core.ops.range.Range Std.Usize) (bound : Std.Usize)
  (values : alloc.vec.Vec Std.U128) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => session.Session.own_rank_loop.body bound values
      iter1 fits1)
    (iter, fits)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::own_rank]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.own_rank
  (form : moulin_core.pack.Vector) (bytes : Slice Std.U8) (bound : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U128)
    glaze_lasting.error.Abort)
  := do
  let i := Slice.len bytes
  let s ← lift (Array.to_slice (Array.make 1#usize [ form ]))
  let i1 ← moulin_core.pack.len s
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form (i = i1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let values ← moulin_mpc.wire.read_long form bytes
    let i2 := alloc.vec.Vec.len values
    let fits ←
      session.Session.own_rank_loop { start := 0#usize, «end» := i2 } bound
        values true
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form fits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok values)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U128) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U128) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::take_sums]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.take_sums_loop0.body
  (p : session.Plan) (signers : Std.Usize) (all : alloc.vec.Vec Std.U128)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) all
        i
    let i2 ← lift (UScalar.cast .U128 signers)
    let i3 ← session.Plan.bits p
    let i4 ← i2 <<< i3
    ok (cont (iter1, fits && (i1 < i4)))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::take_sums]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.take_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (p : session.Plan)
  (signers : Std.Usize) (all : alloc.vec.Vec Std.U128) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => session.Session.take_sums_loop0.body p signers all
      iter1 fits1)
    (iter, fits)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::take_sums]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.take_sums_loop1.body
  (rank : Std.Usize) (signers : Std.Usize) (moves : alloc.vec.Vec Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some x =>
    let i ← x / glaze_lasting_samples.params.DEGREE
    let i1 ← signers * i
    let i2 ← rank + i1
    let i3 ← glaze_lasting_samples.params.DEGREE * i2
    let i4 ← x % glaze_lasting_samples.params.DEGREE
    let «at» ← i3 + i4
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        «at»
    let i6 ← lift (UScalar.hcast .I64 glaze_lasting.zq.FOLD)
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        moves x
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← i6 * i8
    let i10 ← lift (core.num.I64.wrapping_sub i5 i9)
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 «at»
    let v2 := index_mut_back i10
    let s1 := deref_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::take_sums]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.take_sums_loop1
  (iter : core.ops.range.Range Std.Usize) (rank : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (signers : Std.Usize)
  (moves : alloc.vec.Vec Std.U128) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, s1) => session.Session.take_sums_loop1.body rank signers moves
      iter1 s1)
    (iter, s)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::take_sums]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.take_sums_loop2.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (cut : Std.U32)
  (all : alloc.vec.Vec Std.U128) (half : glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (alloc.vec.Vec glaze_lasting.zq.Zq)) ((moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s2, v))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) all
        i
    let i2 ← lift (UScalar.hcast .I128 i1)
    let i3 ← moulin_mpc.ring.int192.I192.from_i128 i2
    let i4 ← moulin_mpc.ring.int192.I192.shl i3 cut
    let z ← glaze_lasting.zq.Zq.from_big i4
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z half
    let v1 ← alloc.vec.Vec.push v z1
    let z2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 i
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let z3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v2 i
    let z4 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z2 z3
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s1
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v3 i
    let z5 ← glaze_lasting.zq.Zq.from_i64 i5
    let z6 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z4 z5
    let s3 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes s2 z6
    ok (cont (iter1, s3, v1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::take_sums]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.take_sums_loop2
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (cut : Std.U32)
  (all : alloc.vec.Vec Std.U128) (half : glaze_lasting.zq.Zq) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, s3, v1) => session.Session.take_sums_loop2.body s s2 cut all
      half iter1 s3 v1)
    (iter, s1, v)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::take_sums]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.take_sums
  (self : session.Session) (sums : Slice Std.U8) (quotients : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    session.Session)
  := do
  let signers ← glaze_lasting.pairs.Pairs.len self.pairs
  let c ← session.Session.constants self
  let forms ← session.sum_forms self.plan signers
  let i := Slice.len sums
  let s ← lift (Array.to_slice forms)
  let i1 ← moulin_core.pack.len s
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form (i = i1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.pack.Vector))
        forms { «end» := 1#usize }
    let i2 ← moulin_core.pack.len s1
    let (low, high) ← core.slice.Slice.split_at sums i2
    let v ← Array.index_usize forms 0#usize
    let all ← moulin_core.pack.Vector.read_wide v low
    let v1 ← Array.index_usize forms 1#usize
    let v2 ← moulin_core.pack.Vector.read_wide v1 high
    let (all1, _) ← alloc.vec.Vec.append Global all v2
    let i3 := alloc.vec.Vec.len all1
    let fits ←
      session.Session.take_sums_loop0 { start := 0#usize, «end» := i3 }
        self.plan signers all1 true
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form fits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v3 ← session.quotient_form self.plan signers self.pairs.place
      let r2 ← session.Session.own_rank v3 quotients signers
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i4 := alloc.vec.Vec.len val
        let s2 ←
          session.Session.take_sums_loop1 { start := 0#usize, «end» := i4 }
            self.pairs.place self.phase signers val
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) s2
        let s3 := alloc.vec.Vec.deref v4
        let s4 ← ring.slots s3
        let i5 ← lift (UScalar.cast .U128 signers)
        let i6 ← c.cut - 1#u32
        let i7 ← i5 <<< i6
        let half ← glaze_lasting.zq.Zq.from_words i7 0#u64
        let i8 := alloc.vec.Vec.len all1
        let v5 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i8
        let s5 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v5
        let i9 := alloc.vec.Vec.len all1
        let v6 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i9
        let i10 := alloc.vec.Vec.len all1
        let (s6, v7) ←
          session.Session.take_sums_loop2 { start := 0#usize, «end» := i10 }
            self.keyed s5 v6 s2 c.cut all1 half
        ok (core.result.Result.Ok (),
          { self with rest := s6, ct := v7, phase := s2, slots := s4 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::uploaded]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.uploaded_loop.body
  (p : glaze_lasting.pairs.Pairs) (p1 : session.Plan)
  (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v : ring.Vectors)
  (v1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v5 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i1 : Std.U64)
  (loaded : glaze_lasting_samples.store.Loaded) (h : Std.Usize)
  (rows : Std.Usize)
  (received : alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
  glaze_lasting_samples.samples.Counters)) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v6 : alloc.vec.Vec session.Macs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    session.Macs)) (glaze_lasting.pairs.Pairs × (alloc.vec.Vec session.Macs)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (p, v6))
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let prover ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.set i2
    let f ← glaze_lasting_samples.store.Loaded.form loaded
    let rank ← glaze_lasting_samples.params.Form.impl.own f
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let i4 ← lift (UScalar.cast_fromBool .Usize (p.place > i3))
    let i5 ← p.place - i4
    let i6 ← h * i5
    let slice ← rows + i6
    let label ←
      session.Session.label
        {
          pairs := p,
          plan := p1,
          load := l,
          sid := a,
          weighed := a1,
          stage := i,
          draws := o,
          vectors := v,
          weights := v1,
          keyed := s,
          rest := s1,
          ct := v2,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v3,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v4,
          tags := v5,
          keys := v6,
          verdict := s7,
          spent := i1
        } loaded prover
    let (_, on) ← glaze_lasting_samples.store.Loaded.toward loaded prover
    let s8 ←
      lift (Array.to_slice
        (Array.make 2#usize [
          ({ first := 0#usize, count := rows } :
          glaze_lasting_samples.inner.Part), ({ first := slice, count := h } :
          glaze_lasting_samples.inner.Part)
          ]))
    let «public» ← glaze_lasting_samples.inner.Vectors.over label rank s8
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) on.digits
    let s9 := alloc.vec.Vec.deref v7
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) on.long
    let s10 := alloc.vec.Vec.deref v8
    let s11 ←
      lift (Array.to_slice
        (Array.make 2#usize [
          ({ first := 0#usize, count := rows } :
          glaze_lasting_samples.inner.Part), ({ first := slice, count := h } :
          glaze_lasting_samples.inner.Part)
          ]))
    let (v9, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
        glaze_lasting_samples.samples.Counters)) received k
    let s12 := alloc.vec.Vec.deref v9
    let (_, c) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
        glaze_lasting_samples.samples.Counters)) received k
    let keys ←
      glaze_lasting_samples.samples.keys
        glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s9 s10
        «public» s11 s12 c
    let m ← session.Macs.new keys
    let v10 ← alloc.vec.Vec.push v6 m
    ok (cont (iter1, v10))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::uploaded]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.uploaded_loop
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (p1 : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v : ring.Vectors)
  (v1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v5 : alloc.vec.Vec session.Macs)
  (v6 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i1 : Std.U64)
  (loaded : glaze_lasting_samples.store.Loaded) (h : Std.Usize)
  (rows : Std.Usize)
  (received : alloc.vec.Vec ((alloc.vec.Vec moulin_mpc.ring.int192.I192) ×
  glaze_lasting_samples.samples.Counters)) (others : alloc.vec.Vec Std.Usize) :
  Result (glaze_lasting.pairs.Pairs × (alloc.vec.Vec session.Macs))
  := do
  loop
    (fun (iter1, v7) => session.Session.uploaded_loop.body p p1 l a a1 i o v v1
      s s1 v2 s2 s3 s4 s5 v3 o1 o2 s6 v4 v5 s7 i1 loaded h rows received others
      iter1 v7)
    (iter, v6)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::uploaded]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.uploaded
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) (sums : Slice Std.U8) (quotients : Slice Std.U8)
  (beside : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    session.Session)
  := do
  let (r, self1) ← session.Session.turn self 1#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Session.admitted self1 loaded
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, self2) ← session.Session.take_sums self1 sums quotients
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let h ← session.Plan.handed self2.plan
        let rows ← session.Plan.rows self2.plan
        let r3 ← session.Session.received self2 before landed «at» beside
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let others ← session.Session.others self2
          let i := alloc.vec.Vec.len others
          let (p, v) ←
            session.Session.uploaded_loop { start := 0#usize, «end» := i }
              self2.pairs self2.plan self2.load self2.sid self2.weighed
              self2.stage self2.draws self2.vectors self2.weights self2.keyed
              self2.rest self2.ct self2.phase self2.slots self2.products
              self2.y self2.z self2.matrix self2.early self2.pads self2.held
              self2.tags self2.keys self2.verdict self2.spent loaded h rows val
              others
          ok (core.result.Result.Ok (),
            { self2 with pairs := p, stage := 2#u8, keys := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
          ok (r4, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
        ok (r3, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::project_on]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.project_on_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) («over» : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) × Std.U64)
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (moved, «over»))
  | some r =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v r
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 r
    let i2 ← moulin_mpc.ring.int192.I192.low_i128 i1
    let i3 ← lift (core.num.I128.wrapping_add i i2)
    let i4 ← bits - 1#u32
    let i5 ← 1#i128 <<< i4
    let i6 ← lift (core.num.I128.wrapping_add i3 i5)
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v2 r
    let v3 := index_mut_back i6
    let moved1 := deref_mut_back v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved1
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v4 r
    let i8 ← lift (IScalar.hcast .U128 i7)
    let i9 ← i8 >>> 64#i32
    let i10 ← bits - 64#u32
    let i11 ← i9 >>> i10
    let i12 ← lift (UScalar.cast .U64 i11)
    let over1 ← lift («over» ||| i12)
    ok (cont (iter1, moved1, over1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::project_on]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.project_on_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) («over» : Std.U64)
  (bits : Std.U32) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) × Std.U64)
  := do
  loop
    (fun (iter1, moved1, over1) => session.Session.project_on_loop0.body s bits
      iter1 moved1 over1)
    (iter, moved, «over»)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::project_on]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.project_on_loop1.body
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (sent : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × (alloc.vec.Vec Std.U128)) ((alloc.vec.Vec Std.I128) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, sent))
  | some r =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v1 r
    let i1 ← lift (IScalar.hcast .U128 i)
    let sent1 ← alloc.vec.Vec.push sent i1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v2 r
    let i3 ← bits - 1#u32
    let i4 ← 1#i128 <<< i3
    let i5 ← i2 - i4
    let v3 ← alloc.vec.Vec.push v i5
    ok (cont (iter1, v3, sent1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::project_on]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.project_on_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) (bits : Std.U32)
  (sent : alloc.vec.Vec Std.U128) :
  Result ((alloc.vec.Vec Std.I128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, v1, sent1) => session.Session.project_on_loop1.body moved bits
      iter1 v1 sent1)
    (iter, v, sent)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::project_on]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.project_on
  (self : session.Session) (matrix1 : matrix.Matrix) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort) × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 2#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← matrix.Matrix.short matrix1
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Matrix b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) self1.phase
      let s := alloc.vec.Vec.deref v
      let moved ← matrix.Matrix.times matrix1 s
      let c ← session.Session.constants self1
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I128.Insts.ZeroizeDefaultIsZeroes) moved
      let i := alloc.vec.Vec.len v1
      let (moved1, «over») ←
        session.Session.project_on_loop0 { start := 0#usize, «end» := i }
          self1.y moved 0#u64 c.z_bits
      let r2 ←
        glaze_lasting.error.check glaze_lasting.error.Abort.OwnProjection («over»
          = 0#u64)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I128.Insts.ZeroizeDefaultIsZeroes) moved1
        let s1 := alloc.vec.Vec.deref v2
        ct.open_slice core.marker.CopyI128 s1
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I128.Insts.ZeroizeDefaultIsZeroes) moved1
        let i1 := alloc.vec.Vec.len v3
        let sent := alloc.vec.Vec.with_capacity Std.U128 i1
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I128.Insts.ZeroizeDefaultIsZeroes) moved1
        let i2 := alloc.vec.Vec.len v4
        let (v5, sent1) ←
          session.Session.project_on_loop1 { start := 0#usize, «end» := i2 }
            self1.z moved1 c.z_bits sent
        let i3 := alloc.vec.Vec.len sent1
        let v6 ← moulin_core.pack.Vector.integers i3 c.z_bits
        let s2 := alloc.vec.Vec.deref sent1
        let out ←
          moulin_core.pack.Vector.write_wide v6 (alloc.vec.Vec.new Std.U8) s2
        let s3 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
            (alloc.vec.Vec.new moulin_mpc.ring.int192.I192)
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ out ] : Array
            (alloc.vec.Vec Std.U8) 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (core.result.Result.Ok ret,
          {
            self1
              with
              stage := 3#u8, y := s3, z := v5, matrix := (some matrix1)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::project]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.project
  (self : session.Session) (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort) × session.Session)
  := do
  let i ← glaze_lasting_samples.params.DEGREE * self.plan.samples
  let m ← matrix.Matrix.read self.plan.class seed i
  session.Session.project_on self m

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::projected]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.projected_loop.body
  (sums : alloc.vec.Vec Std.U128) (signers : Std.Usize) (i : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (length : moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × moulin_mpc.ring.int192.I192) ((alloc.vec.Vec Std.I128) ×
    moulin_mpc.ring.int192.I192))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, length))
  | some r =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) sums
        r
    let i2 ← lift (UScalar.hcast .I128 i1)
    let i3 ← lift (UScalar.hcast .I128 signers)
    let i4 ← i - 1#u32
    let i5 ← i3 <<< i4
    let i6 ← i2 - i5
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v r
    let z ← i6 - i7
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v r
    let i8 ← moulin_mpc.ring.int192.I192.from_i128 z
    let i9 ← moulin_mpc.ring.int192.I192.mul_i128 i8 z
    let length1 ← moulin_mpc.ring.int192.I192.add length i9
    let v1 := index_mut_back z
    ok (cont (iter1, v1, length1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::projected]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.projected_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (sums : alloc.vec.Vec Std.U128) (signers : Std.Usize)
  (length : moulin_mpc.ring.int192.I192) (i : Std.U32) :
  Result ((alloc.vec.Vec Std.I128) × moulin_mpc.ring.int192.I192)
  := do
  loop
    (fun (iter1, v1, length1) => session.Session.projected_loop.body sums
      signers i iter1 v1 length1)
    (iter, v, length)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::projected]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.projected
  (self : session.Session) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    session.Session)
  := do
  let (r, self1) ← session.Session.turn self 3#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← moulin_mpc.channel.Landed.forms landed «at»
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) v 0#usize
    let s ← moulin_mpc.channel.Landed.impl.common landed «at»
    let sums ← moulin_core.pack.Vector.read_wide v1 s
    let signers ← glaze_lasting.pairs.Pairs.len self1.pairs
    let c ← session.Session.constants self1
    let (v2, length) ←
      session.Session.projected_loop { start := 0#usize, «end» := c.rows }
        self1.z sums signers moulin_mpc.ring.int192.I192.ZERO c.z_bits
    let i ← lift (UScalar.cast .U64 signers)
    let i1 ← i - 1#u64
    let i2 ← moulin_mpc.ring.int192.I192.mul_u64 c.beta_z i1
    let i3 ← moulin_mpc.ring.int192.I192.less i2 length
    let r1 ←
      glaze_lasting.error.check glaze_lasting.error.Abort.Projection (i3 =
        0#u64)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), { self1 with stage := 4#u8, z := v2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, { self1 with z := v2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.weigh_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) weights i
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithNegZq.neg z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) weights i
    let weights1 := index_mut_back z1
    ok (cont (iter1, weights1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, weights1) => session.Session.weigh_loop0_loop0.body iter1
      weights1)
    (iter, weights)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.weigh_loop0.body
  (v : ring.Vectors) (matrix1 : matrix.Matrix)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (chi : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (back : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (lasting : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq))) (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
    × (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, chi, back, lasting))
  | some l =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_lasting.zq.Zq)) chi l
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let (s2, s3) ← glaze_lasting.zq.Zq.fill s s1
    let v2 := deref_mut_back s3
    let chi1 := index_mut_back v2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) chi1 l
    let s4 := alloc.vec.Vec.deref v3
    let v4 ← matrix.Matrix.back matrix1 s4
    let back1 ← alloc.vec.Vec.push back v4
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) back1 l
    let s5 := alloc.vec.Vec.deref v5
    let weights ← ring.Vectors.adjoint v s5
    let i := alloc.vec.Vec.len weights
    let weights1 ←
      session.Session.weigh_loop0_loop0 { start := 0#usize, «end» := i }
        weights
    let lasting1 ← alloc.vec.Vec.push lasting weights1
    ok (cont (iter1, s2, chi1, back1, lasting1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (v : ring.Vectors)
  (matrix1 : matrix.Matrix) (s : mldsa.keccak.Stream)
  (chi : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (back : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (lasting : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
    × (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, s1, chi1, back1, lasting1) => session.Session.weigh_loop0.body
      v matrix1 iter1 s1 chi1 back1 lasting1)
    (iter, s, chi, back, lasting)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop body 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.weigh_loop1_loop0.body
  (rows : Std.Usize) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some m =>
    let z ←
      if l = m
      then ok glaze_lasting.zq.Zq.ONE
      else ok glaze_lasting.zq.Zq.ZERO
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_lasting.zq.Zq)) lanes l
    let i ← 2#usize * session.CLAIMS
    let i1 ← rows + i
    let i2 ← i1 + m
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v i2
    let v1 := index_mut_back1 z
    let lanes1 := index_mut_back v1
    ok (cont (iter1, lanes1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.weigh_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : Std.Usize)
  (lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) (l : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, lanes1) => session.Session.weigh_loop1_loop0.body rows l iter1
      lanes1)
    (iter, lanes)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.weigh_loop1.body
  (rows : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream)
  (lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))) (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some l =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_lasting.zq.Zq)) lanes l
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let (s2, s3) ← glaze_lasting.zq.Zq.fill s s1
    let v1 := deref_mut_back s3
    let lanes1 := index_mut_back v1
    let lanes2 ←
      session.Session.weigh_loop1_loop0
        { start := 0#usize, «end» := glaze_lasting_samples.params.TOSSED } rows
        lanes1 l
    ok (cont (iter1, s2, lanes2))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : Std.Usize)
  (s : mldsa.keccak.Stream)
  (lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, s1, lanes1) => session.Session.weigh_loop1.body rows iter1 s1
      lanes1)
    (iter, s, lanes)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::weigh]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.weigh
  (self : session.Session) (toss : Array Std.U8 64#usize)
  (digest : Array Std.U8 64#usize) :
  Result ((core.result.Result session.Early glaze_lasting.error.Abort) ×
    session.Session)
  := do
  let (o, o1) := core.option.Option.take self.matrix
  let r ← core.option.Option.ok_or o glaze_lasting.error.Abort.State
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let rows ← session.Plan.rows self.plan
    let s ←
      lift (Array.to_slice
        (Array.make 18#usize [
          103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 101#u8, 118#u8,
          101#u8, 114#u8, 115#u8, 47#u8, 101#u8, 97#u8, 114#u8, 108#u8, 121#u8
          ]))
    let x ← mldsa.keccak.Xof.labelled s
    let s1 ← lift (Array.to_slice digest)
    let x1 ← mldsa.keccak.Xof.with x s1
    let s2 ← mldsa.keccak.Xof.finish x1
    let v ←
      alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
        glaze_lasting.zq.Zq.ZERO rows
    let chi ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec
        glaze_lasting.zq.Zq.Insts.CoreCloneClone) v session.CLAIMS
    let beta := Array.repeat 3#usize glaze_lasting.zq.Zq.ZERO
    let back :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_lasting.zq.Zq)
        session.CLAIMS
    let lasting :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_lasting.zq.Zq)
        session.CLAIMS
    let (s3, chi1, back1, lasting1) ←
      session.Session.weigh_loop0 { start := 0#usize, «end» := session.CLAIMS }
        self.vectors val s2 chi back lasting
    let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut beta)
    let (_, s5) ← glaze_lasting.zq.Zq.fill s3 s4
    let s6 ←
      lift (Array.to_slice
        (Array.make 26#usize [
          103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 101#u8, 118#u8,
          101#u8, 114#u8, 115#u8, 47#u8, 101#u8, 97#u8, 114#u8, 108#u8, 121#u8,
          45#u8, 99#u8, 111#u8, 108#u8, 117#u8, 109#u8, 110#u8, 115#u8
          ]))
    let x2 ← mldsa.keccak.Xof.labelled s6
    let s7 ← lift (Array.to_slice toss)
    let x3 ← mldsa.keccak.Xof.with x2 s7
    let s8 ← mldsa.keccak.Xof.finish x3
    let i ← session.Plan.first self.plan self.plan.groups
    let v1 ←
      alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
        glaze_lasting.zq.Zq.ZERO i
    let lanes ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec
        glaze_lasting.zq.Zq.Insts.CoreCloneClone) v1
        glaze_lasting_samples.params.TOSSED
    let beta1 := to_slice_mut_back s5
    let lanes1 ←
      session.Session.weigh_loop1
        { start := 0#usize, «end» := glaze_lasting_samples.params.TOSSED } rows
        s8 lanes
    let s9 ← lift (Array.to_slice beta1)
    let v2 ← check.powers s9
    ok (core.result.Result.Ok
      {
        chi := chi1,
        back := back1,
        lasting := lasting1,
        beta := v2,
        lanes := lanes1
      }, { self with matrix := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Early (core.convert.FromSame glaze_lasting.error.Abort)
        residual
    ok (r1, { self with matrix := o1 })

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (w : session.Early) (iter : core.ops.range.Range Std.Usize)
  (keyed : Array glaze_lasting.zq.Zq 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_lasting.zq.Zq 3#usize)) (session.Early × (Array glaze_lasting.zq.Zq
    3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, keyed))
  | some l =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) w.back l
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let s2 := alloc.vec.Vec.deref v1
    let z ← glaze_lasting.zq.dot s1 s2
    let a ← Array.update keyed l z
    ok (cont (iter1, a))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (w : session.Early) (keyed : Array glaze_lasting.zq.Zq 3#usize) :
  Result (session.Early × (Array glaze_lasting.zq.Zq 3#usize))
  := do
  loop
    (fun (iter1, keyed1) => session.Session.impl.early_loop0.body s w iter1
      keyed1)
    (iter, keyed)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop1_loop0.body
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v1 : alloc.vec.Vec session.Macs)
  (loaded : glaze_lasting_samples.store.Loaded)
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v6 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (weight : glaze_lasting.zq.Zq) (keyed : Array glaze_lasting.zq.Zq 3#usize)
  (k : Std.Usize) (partner : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : Array glaze_lasting.zq.Zq 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) × (Array
    glaze_lasting.zq.Zq 5#usize)) ((moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (Array glaze_lasting.zq.Zq 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, sent))
  | some l =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) v k
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v7
    let z ←
      session.Early.fresh
        { chi := v2, back := v3, lasting := v4, beta := v5, lanes := v6 } l s1
    let z1 ← Array.index_usize keyed l
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z1
    let a ← Array.update sent l z2
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice session.Macs)
        v1 k
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) m.joined
    let s2 := alloc.vec.Vec.deref v8
    let (t, _) ← glaze_lasting_samples.store.Loaded.toward loaded partner
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) t.joined
    let s3 := alloc.vec.Vec.deref v9
    let z3 ←
      session.Early.claim
        { chi := v2, back := v3, lasting := v4, beta := v5, lanes := v6 } l s2
        weight s3
    let sums1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes sums z3
    ok (cont (iter1, sums1, a))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v1 : alloc.vec.Vec session.Macs)
  (loaded : glaze_lasting_samples.store.Loaded)
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v6 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (weight : glaze_lasting.zq.Zq) (keyed : Array glaze_lasting.zq.Zq 3#usize)
  (k : Std.Usize) (partner : Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : Array glaze_lasting.zq.Zq 5#usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (Array glaze_lasting.zq.Zq 5#usize))
  := do
  loop
    (fun (iter1, sums1, sent1) => session.Session.impl.early_loop1_loop0.body v
      v1 loaded v2 v3 v4 v5 v6 weight keyed k partner iter1 sums1 sent1)
    (iter, sums, sent)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop body 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop1_loop1.body
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sent : Array glaze_lasting.zq.Zq 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_lasting.zq.Zq 5#usize)) (Array glaze_lasting.zq.Zq 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sent)
  | some l =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) v1 l
    let s := alloc.vec.Vec.deref v2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) v k
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v3
    let z ← glaze_lasting.zq.dot s s2
    let i ← session.CLAIMS + l
    let a ← Array.update sent i z
    ok (cont (iter1, a))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) (k : Std.Usize)
  (sent : Array glaze_lasting.zq.Zq 5#usize) :
  Result (Array glaze_lasting.zq.Zq 5#usize)
  := do
  loop
    (fun (iter1, sent1) => session.Session.impl.early_loop1_loop1.body v v1 k
      iter1 sent1)
    (iter, sent)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop1.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (a : Array Std.U8 64#usize) (i1 : Std.U8) (o : Option session.Early)
  (v1 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (loaded : glaze_lasting_samples.store.Loaded)
  (digest : Array Std.U8 64#usize) (w : session.Early)
  (others : alloc.vec.Vec Std.Usize) (weight : glaze_lasting.zq.Zq)
  (keyed : Array glaze_lasting.zq.Zq 3#usize)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec session.Macs)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    session.Macs) × (alloc.vec.Vec Std.U8)) ((core.result.Result (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) glaze_lasting.error.Abort) × (Array Std.U8
    64#usize) × Std.U8 × (Option session.Early) × (alloc.vec.Vec
    session.Macs)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    let s := alloc.vec.Vec.deref out
    ct.open_slice core.marker.CopyU8 s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ out ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (done (core.result.Result.Ok ret, digest, 5#u8, some w, v2))
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let partner ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i2
    let (m, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        session.Macs) v2 k
    let (columns, o2) := core.option.Option.take m.columns
    let i3 ←
      glaze_lasting_samples.params.TOSSED *
        glaze_lasting_samples.params.COLUMNS
    let i4 ← i3 + session.CLAIMS
    let v3 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i4
    let sums ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v3
    let r ← core.option.Option.ok_or columns glaze_lasting.error.Abort.State
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref w.lanes
      let s1 ←
        glaze_lasting_samples.samples.Table.sums
          glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus val s
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s1
      let s2 := alloc.vec.Vec.deref v4
      let sums1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes sums s2
      let sent := Array.repeat 5#usize glaze_lasting.zq.Zq.ZERO
      let v5 := index_mut_back { m with columns := o2 }
      let (sums2, sent1) ←
        session.Session.impl.early_loop1_loop0
          { start := 0#usize, «end» := session.CLAIMS } v1 v5 loaded 
          w.chi w.back w.lasting w.beta w.lanes weight keyed k partner sums1
          sent
      let sent2 ←
        session.Session.impl.early_loop1_loop1
          { start := 0#usize, «end» := glaze_lasting_samples.params.TOSSED } v1
          w.lanes k sent1
      let i5 ← session.CLAIMS + glaze_lasting_samples.params.TOSSED
      let i6 ← glaze_lasting.zq.bytes i5
      let i7 ← i6 + 64#usize
      let message := alloc.vec.Vec.with_capacity Std.U8 i7
      let s3 ← lift (Array.to_slice sent2)
      let message1 ← glaze_lasting.zq.pack s3 message
      let i8 ←
        glaze_lasting.pairs.Pairs.party { set := v, place := i, keys := z }
      let s4 := alloc.vec.Vec.deref message1
      let v6 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) sums2
      let s5 := alloc.vec.Vec.deref v6
      let hash ←
        session.hashed digest (Array.make 2#usize [ i8, partner ]) s4 s5
      let s6 ← lift (Array.to_slice hash)
      let message2 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s6
      let i9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          others k
      let s7 ← lift (Array.to_slice digest)
      let s8 := alloc.vec.Vec.deref message2
      let out1 ←
        glaze_lasting.pairs.Pairs.hand { set := v, place := i, keys := z } i9
          session.EARLY s7 s8 out
      ok (cont (iter1, v5, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      let v4 := index_mut_back { m with columns := o2 }
      ok (done (r1, a, i1, o, v4))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.impl.early_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (a : Array Std.U8 64#usize) (i1 : Std.U8) (o : Option session.Early)
  (v1 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v2 : alloc.vec.Vec session.Macs)
  (loaded : glaze_lasting_samples.store.Loaded)
  (digest : Array Std.U8 64#usize) (w : session.Early)
  (others : alloc.vec.Vec Std.Usize) (weight : glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec Std.U8) (keyed : Array glaze_lasting.zq.Zq 3#usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort) × (Array Std.U8 64#usize) × Std.U8 × (Option
    session.Early) × (alloc.vec.Vec session.Macs))
  := do
  loop
    (fun (iter1, v3, out1) => session.Session.impl.early_loop1.body v i z a i1
      o v1 loaded digest w others weight keyed iter1 v3 out1)
    (iter, v2, out)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::early]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.impl.early
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (toss : Array Std.U8 64#usize) (digest : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort) × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 4#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Session.admitted self1 loaded
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, self2) ← session.Session.weigh self1 toss digest
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let others ← session.Session.others self2
        let weight ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_lasting.zq.Zq) self2.weights self2.pairs.place
        let keyed := Array.repeat 3#usize glaze_lasting.zq.Zq.ZERO
        let (w, keyed1) ←
          session.Session.impl.early_loop0
            { start := 0#usize, «end» := session.CLAIMS } self2.keyed val keyed
        let i := alloc.vec.Vec.len others
        let (r3, a, i1, o, v) ←
          session.Session.impl.early_loop1 { start := 0#usize, «end» := i }
            self2.pairs.set self2.pairs.place self2.pairs.keys self2.weighed
            self2.stage self2.early self2.held self2.tags loaded digest w
            others weight (alloc.vec.Vec.new Std.U8) keyed1
        ok (r3,
          { self2 with weighed := a, stage := i1, early := o, tags := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.test_early_loop0_loop0.body
  (v : alloc.vec.Vec Std.I128)
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (off : Array glaze_lasting.zq.Zq 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_lasting.zq.Zq 3#usize)) (Array glaze_lasting.zq.Zq 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some r =>
    let (z, index_mut_back) ← Array.index_mut_usize off l
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) v1 l
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v2 r
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v r
    let z2 ← glaze_lasting.zq.Zq.from_i128 i
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z1 z2
    let z4 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign z z3
    let a := index_mut_back z4
    ok (cont (iter1, a))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.test_early_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (off : Array glaze_lasting.zq.Zq 3#usize) (l : Std.Usize) :
  Result (Array glaze_lasting.zq.Zq 3#usize)
  := do
  loop
    (fun (iter1, off1) => session.Session.test_early_loop0_loop0.body v v1 l
      iter1 off1)
    (iter, off)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.test_early_loop0.body
  (p : glaze_lasting.pairs.Pairs) (p1 : session.Plan)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v : alloc.vec.Vec Std.I128)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (w : session.Early) (iter : core.ops.range.Range Std.Usize)
  (off : Array glaze_lasting.zq.Zq 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_lasting.zq.Zq 3#usize)) (glaze_lasting.pairs.Pairs × session.Early ×
    (Array glaze_lasting.zq.Zq 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, w, off))
  | some l =>
    let s2 := alloc.vec.Vec.deref w.beta
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s1
    let i ← session.Plan.pads p1
    let i1 ← i * p.place
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        glaze_lasting.zq.Zq) v1 { start := i1 }
    let own ← check.joined s2 s3 l
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) w.back l
    let s4 := alloc.vec.Vec.deref v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let s5 := alloc.vec.Vec.deref v3
    let z ← glaze_lasting.zq.dot s4 s5
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add own z
    let a ← Array.update off l z1
    let i2 := alloc.vec.Vec.len v
    let off1 ←
      session.Session.test_early_loop0_loop0 { start := 0#usize, «end» := i2 }
        v w.chi a l
    ok (cont (iter1, off1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.test_early_loop0
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (p1 : session.Plan)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v : alloc.vec.Vec Std.I128)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (w : session.Early) (off : Array glaze_lasting.zq.Zq 3#usize) :
  Result (glaze_lasting.pairs.Pairs × session.Early × (Array
    glaze_lasting.zq.Zq 3#usize))
  := do
  loop
    (fun (iter1, off1) => session.Session.test_early_loop0.body p p1 s v s1 w
      iter1 off1)
    (iter, off)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop body 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.test_early_loop1_loop0.body
  (v : alloc.vec.Vec glaze_lasting.zq.Zq) (v1 : alloc.vec.Vec session.Macs)
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v6 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (others : alloc.vec.Vec Std.Usize) (k : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : alloc.vec.Vec glaze_lasting.zq.Zq) (digit : glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (off : Array glaze_lasting.zq.Zq 3#usize)
  (due : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_lasting.zq.Zq 3#usize) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) ((Array glaze_lasting.zq.Zq 3#usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (off, due))
  | some l =>
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice session.Macs)
        v1 k
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) m.joined
    let s1 := alloc.vec.Vec.deref v7
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v i
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let s2 := alloc.vec.Vec.deref v8
    let keys ←
      session.Early.claim
        { chi := v2, back := v3, lasting := v4, beta := v5, lanes := v6 } l s1
        z s2
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) sent l
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul digit z1
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub keys z2
    let due1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes due z3
    let (z4, index_mut_back) ← Array.index_mut_usize off l
    let z5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) sent l
    let z6 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z4 z5
    let a := index_mut_back z6
    ok (cont (iter1, a, due1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop 3:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.test_early_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.Zq) (v1 : alloc.vec.Vec session.Macs)
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v6 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (others : alloc.vec.Vec Std.Usize) (off : Array glaze_lasting.zq.Zq 3#usize)
  (k : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : alloc.vec.Vec glaze_lasting.zq.Zq)
  (due : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (digit : glaze_lasting.zq.Zq) :
  Result ((Array glaze_lasting.zq.Zq 3#usize) × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, off1, due1) => session.Session.test_early_loop1_loop0.body v
      v1 v2 v3 v4 v5 v6 others k s sent digit iter1 off1 due1)
    (iter, off, due)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.test_early_loop1.body
  (p : glaze_lasting.pairs.Pairs) (p1 : session.Plan)
  (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v : ring.Vectors)
  (v1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v5 : alloc.vec.Vec session.Macs) (i1 : Std.U64)
  (loaded : glaze_lasting_samples.store.Loaded)
  (before : Array Std.U8 64#usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) ×
  (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))) (w : session.Early)
  (others : alloc.vec.Vec Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v6 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize))
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (off : Array glaze_lasting.zq.Zq 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    session.Macs) × (moulin_core.secret.Secret (Array Std.U64 2#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) × (Array
    glaze_lasting.zq.Zq 3#usize)) ((core.result.Result
    glaze_lasting_samples.store.Write glaze_lasting.error.Abort) ×
    glaze_lasting.pairs.Pairs × session.Plan × glaze_lasting.ext.Load × (Array
    Std.U8 64#usize) × (Array Std.U8 64#usize) × Std.U8 × (Option
    glaze_lasting.draws.Draws) × ring.Vectors × (alloc.vec.Vec
    glaze_lasting.zq.Zq) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (alloc.vec.Vec glaze_lasting.zq.Zq) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    (alloc.vec.Vec Std.I128) × (Option matrix.Matrix) × (Option session.Early)
    × (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) × (alloc.vec.Vec session.Macs) × (alloc.vec.Vec
    session.Macs) × (moulin_core.secret.Secret (Array Std.U64 2#usize)) ×
    Std.U64 × glaze_lasting_samples.store.Loaded))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none =>
    let i2 ← session.Plan.first p1 0#usize
    let self ←
      session.Session.erase
        {
          pairs := p,
          plan := p1,
          load := l,
          sid := a,
          weighed := a1,
          stage := i,
          draws := o,
          vectors := v,
          weights := v1,
          keyed := s,
          rest := s1,
          ct := v2,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v3,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v4,
          tags := v5,
          keys := v6,
          verdict := s7,
          spent := i1
        } 0#usize i2
    let z ← Array.index_usize off 0#usize
    let i3 ← glaze_lasting.zq.Zq.any z
    let z1 ← Array.index_usize off 1#usize
    let i4 ← glaze_lasting.zq.Zq.any z1
    let i5 ← lift (i3 ||| i4)
    let z2 ← Array.index_usize off 2#usize
    let i6 ← glaze_lasting.zq.Zq.any z2
    let i7 ← lift (i5 ||| i6)
    let (a2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.verdict
    let a3 ← Array.update a2 0#usize i7
    let s8 := alloc.vec.Vec.deref partners
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) failed
    let s9 := alloc.vec.Vec.deref v7
    let (w1, loaded1) ← glaze_lasting_samples.store.Loaded.mark loaded s8 s9
    let s10 := deref_mut_back a3
    ok (done (core.result.Result.Ok w1, self.pairs, self.plan, self.load,
      self.sid, self.weighed, 6#u8, self.draws, self.vectors, self.weights,
      self.keyed, self.rest, self.ct, self.phase, self.slots, self.products,
      self.y, self.z, self.matrix, self.early, self.pads, self.held, 
      self.tags, self.keys, s10, self.spent, loaded1))
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let (_, on) ← glaze_lasting_samples.store.Loaded.toward loaded i2
    let (sent, bytes, hash) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec Std.U8) ×
        (alloc.vec.Vec Std.U8))) messages k
    let (m, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        session.Macs) v6 k
    let (o4, o5) := core.option.Option.take m.columns
    let r ← core.option.Option.ok_or o4 glaze_lasting.error.Abort.State
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ←
        glaze_lasting_samples.params.TOSSED *
          glaze_lasting_samples.params.COLUMNS
      let i4 ← i3 + session.CLAIMS
      let v7 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i4
      let due ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v7
      let s8 := alloc.vec.Vec.deref w.lanes
      let v8 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I32.Insts.ZeroizeDefaultIsZeroes) on.digits
      let s9 := alloc.vec.Vec.deref v8
      let s10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          glaze_lasting.zq.Zq) sent { start := session.CLAIMS }
      let s11 ←
        glaze_lasting_samples.samples.Table.expected
          glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus val s8 s9
          s10
      let v9 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s11
      let s12 := alloc.vec.Vec.deref v9
      let due1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes due s12
      let v10 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I32.Insts.ZeroizeDefaultIsZeroes) on.digits
      let s13 := alloc.vec.Vec.deref v10
      let digit ← glaze_lasting_samples.samples.digit_q s13
      let v11 := index_mut_back { m with columns := o5 }
      let (off1, due2) ←
        session.Session.test_early_loop1_loop0
          { start := 0#usize, «end» := session.CLAIMS } v1 v11 w.chi 
          w.back w.lasting w.beta w.lanes others off k on.joined sent due1
          digit
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          partners k
      let i6 ← glaze_lasting.pairs.Pairs.party p
      let s14 := alloc.vec.Vec.deref bytes
      let v12 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) due2
      let s15 := alloc.vec.Vec.deref v12
      let a2 ← session.hashed before (Array.make 2#usize [ i5, i6 ]) s14 s15
      let s16 := alloc.vec.Vec.deref hash
      let i7 ← glaze_lasting_samples.samples.differ a2 s16
      let (v13, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) failed
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v13 k
      let v14 := index_mut_back1 i7
      let failed1 := deref_mut_back v14
      let v15 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) failed1
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v15
          k
      let (a3, deref_mut_back1) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) s7
      let i9 ← Array.index_usize a3 1#usize
      let i10 ← lift (i9 ||| i8)
      let a4 ← Array.update a3 1#usize i10
      let s17 := deref_mut_back1 a4
      ok (cont (iter1, v11, s17, failed1, off1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          glaze_lasting_samples.store.Write (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      let v7 := index_mut_back { m with columns := o5 }
      ok (done (r1, p, p1, l, a, a1, i, o, v, v1, s, s1, v2, s2, s3, s4, s5,
        v3, o1, o2, s6, v4, v5, v7, s7, i1, loaded))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.test_early_loop1
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (p1 : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v : ring.Vectors)
  (v1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v5 : alloc.vec.Vec session.Macs)
  (v6 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i1 : Std.U64)
  (loaded : glaze_lasting_samples.store.Loaded)
  (before : Array Std.U8 64#usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) ×
  (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))) (w : session.Early)
  (others : alloc.vec.Vec Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (off : Array glaze_lasting.zq.Zq 3#usize) :
  Result ((core.result.Result glaze_lasting_samples.store.Write
    glaze_lasting.error.Abort) × glaze_lasting.pairs.Pairs × session.Plan ×
    glaze_lasting.ext.Load × (Array Std.U8 64#usize) × (Array Std.U8 64#usize)
    × Std.U8 × (Option glaze_lasting.draws.Draws) × ring.Vectors ×
    (alloc.vec.Vec glaze_lasting.zq.Zq) × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (alloc.vec.Vec glaze_lasting.zq.Zq)
    × (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    (alloc.vec.Vec Std.I128) × (Option matrix.Matrix) × (Option session.Early)
    × (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) × (alloc.vec.Vec session.Macs) × (alloc.vec.Vec
    session.Macs) × (moulin_core.secret.Secret (Array Std.U64 2#usize)) ×
    Std.U64 × glaze_lasting_samples.store.Loaded)
  := do
  loop
    (fun (iter1, v7, s8, failed1, off1) =>
      session.Session.test_early_loop1.body p p1 l a a1 i o v v1 s s1 v2 s2 s3
      s4 s5 v3 o1 o2 s6 v4 v5 i1 loaded before messages w others partners iter1
      v7 s8 failed1 off1)
    (iter, v6, s7, failed, off)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::test_early]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.test_early
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result glaze_lasting_samples.store.Write
    glaze_lasting.error.Abort) × session.Session ×
    glaze_lasting_samples.store.Loaded)
  := do
  let (r, self1) ← session.Session.turn self 5#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Session.admitted self1 loaded
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ← moulin_mpc.channel.Landed.impl.private landed «at»
      let i ← session.CLAIMS + glaze_lasting_samples.params.TOSSED
      let r2 ← session.Session.read self1 session.EARLY before s i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (o, o1) := core.option.Option.take self1.early
        let r3 ← core.option.Option.ok_or o glaze_lasting.error.Abort.State
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let others ← session.Session.others { self1 with early := o1 }
          let partners ← session.Session.partners { self1 with early := o1 }
          let i1 := alloc.vec.Vec.len partners
          let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
          let failed ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U64.Insts.ZeroizeDefaultIsZeroes) v
          let off := Array.repeat 3#usize glaze_lasting.zq.Zq.ZERO
          let (p, w, off1) ←
            session.Session.test_early_loop0
              { start := 0#usize, «end» := session.CLAIMS } self1.pairs
              self1.plan self1.rest self1.z self1.pads val1 off
          let i2 := alloc.vec.Vec.len partners
          let (r4, p1, p2, l, a, a1, i3, o2, v1, v2, s1, s2, v3, s3, s4, s5,
            s6, v4, o3, o4, s7, v5, v6, v7, s8, i4, loaded1) ←
            session.Session.test_early_loop1 { start := 0#usize, «end» := i2 }
              p self1.plan self1.load self1.sid self1.weighed self1.stage
              self1.draws self1.vectors self1.weights self1.keyed self1.rest
              self1.ct self1.phase self1.slots self1.products self1.y 
              self1.z self1.matrix o1 self1.pads self1.held self1.tags
              self1.keys self1.verdict self1.spent loaded before val w others
              partners failed off1
          ok (r4,
            {
              pairs := p1,
              plan := p2,
              load := l,
              sid := a,
              weighed := a1,
              stage := i3,
              draws := o2,
              vectors := v1,
              weights := v2,
              keyed := s1,
              rest := s2,
              ct := v3,
              phase := s3,
              slots := s4,
              products := s5,
              y := s6,
              z := v4,
              matrix := o3,
              early := o4,
              pads := s7,
              held := v5,
              tags := v6,
              keys := v7,
              verdict := s8,
              spent := i4
            }, loaded1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              glaze_lasting_samples.store.Write (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          ok (r4, { self1 with early := o1 }, loaded)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            glaze_lasting_samples.store.Write (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, self1, loaded)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          glaze_lasting_samples.store.Write (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, self1, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        glaze_lasting_samples.store.Write (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self1, loaded)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::crossed]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.crossed_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (phase : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phase)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let z ← glaze_lasting.zq.Zq.from_i64 i1
    let phase1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes phase z
    ok (cont (iter1, phase1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::crossed]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.crossed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (phase : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, phase1) => session.Session.crossed_loop0.body s iter1 phase1)
    (iter, phase)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::crossed]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.crossed_loop1.body
  (i : Std.Usize) (weight : glaze_lasting.zq.Zq)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (ct1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (phase : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i1 ← x / glaze_lasting_samples.params.DEGREE
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) pairs i1
    let i2 ← Array.index_usize a 0#usize
    let i3 ← glaze_lasting_samples.params.DEGREE * i2
    let i4 ← x % glaze_lasting_samples.params.DEGREE
    let a1 ← i3 + i4
    let i5 ← x / glaze_lasting_samples.params.DEGREE
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) pairs i5
    let i6 ← Array.index_usize a2 1#usize
    let i7 ← glaze_lasting_samples.params.DEGREE * i6
    let i8 ← x % glaze_lasting_samples.params.DEGREE
    let b ← i7 + i8
    let first ←
      if i = 0#usize
      then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_lasting.zq.Zq) ct1 b
      else ok glaze_lasting.zq.Zq.ZERO
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v x
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z weight
    let z2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) ct1 a1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
    let z3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 b
    let z4 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub first z3
    let z5 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z2 z4
    let z6 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z1 z5
    let z7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) ct1 b
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
    let z8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v2 a1
    let z9 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z7 z8
    let z10 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z6 z9
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) phase
    let z11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v3 a1
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) phase
    let z12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v4 b
    let z13 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z11 z12
    let z14 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z10 z13
    let (v5, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v5 x
    let v6 := index_mut_back z14
    let out1 := deref_mut_back v6
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::crossed]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.crossed_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (weight : glaze_lasting.zq.Zq)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (ct1 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (phase : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => session.Session.crossed_loop1.body i weight pairs ct1
      keyed phase iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::crossed]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.crossed
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.phase
  let n := alloc.vec.Vec.len v
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_lasting.zq.Zq) self.weights self.pairs.place
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) loaded.hat
  let f ← glaze_lasting_samples.store.Loaded.form loaded
  let i ← glaze_lasting_samples.params.Form.keyed f
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      glaze_lasting.zq.Zq) v1 { start := i }
  let s1 := alloc.vec.Vec.deref self.plan.products
  let out ← ring.Vectors.bilinear self.vectors s s1
  let ct1 ←
    alloc.vec.CloneVec.clone glaze_lasting.zq.Zq.Insts.CoreCloneClone self.ct
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.keyed
  let s2 := alloc.vec.Vec.deref v2
  let v3 ← alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone s2
  let keyed ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v3
  let v4 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq n
  let phase ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v4
  let phase1 ←
    session.Session.crossed_loop0 { start := 0#usize, «end» := n } self.phase
      phase
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut ct1)
  let s4 ← ring.forward s3
  let (v5, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
  let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v5)
  let s6 ← ring.forward s5
  let (v6, deref_mut_back3) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) phase1
  let (s7, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut v6)
  let s8 ← ring.forward s7
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
  let i1 := alloc.vec.Vec.len v7
  let v8 := deref_mut_back4 s8
  let phase2 := deref_mut_back3 v8
  let v9 := deref_mut_back2 s6
  let keyed1 := deref_mut_back1 v9
  let ct2 := deref_mut_back s4
  session.Session.crossed_loop1 { start := 0#usize, «end» := i1 }
    self.pairs.place weight self.plan.products out ct2 keyed1 phase2

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiply]: loop body 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.multiply_loop0_loop0.body
  (bits : Std.U32) (own : Slice glaze_lasting.zq.Zq)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (iter : core.ops.range.Range Std.Usize)
  (sent : alloc.vec.Vec Std.U64)
  (kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) ((alloc.vec.Vec Std.U64) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sent, kept))
  | some i =>
    let z ← Slice.index_usize own i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) mask
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v i
    let z1 ← glaze_lasting.zq.Zq.from_big i1
    let whole ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
    let i2 ← ring.top whole bits
    let sent1 ← alloc.vec.Vec.push sent i2
    let i3 ← glaze_lasting.zq.Zq.value whole
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) mask
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 i
    let i5 ← moulin_mpc.ring.int192.I192.sub i3 i4
    let f ← glaze_lasting.draws.mod_p i5
    let kept1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes kept f
    ok (cont (iter1, sent1, kept1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiply]: loop 1:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.multiply_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (sent : alloc.vec.Vec Std.U64)
  (kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (own : Slice glaze_lasting.zq.Zq)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) :
  Result ((alloc.vec.Vec Std.U64) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, sent1, kept1) => session.Session.multiply_loop0_loop0.body
      bits own mask iter1 sent1 kept1)
    (iter, sent, kept)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiply]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.multiply_loop0.body
  (p : glaze_lasting.pairs.Pairs) (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i4 : Std.U64)
  (draws : glaze_lasting.draws.Draws) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : alloc.vec.Vec Std.U64)
  (kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (alloc.vec.Vec Std.U64) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) ((alloc.vec.Vec Std.U64) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (sent, kept))
  | some e =>
    let (v8, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) x
    let i5 ← glaze_lasting_samples.params.DEGREE * e
    let i6 ← e + 1#usize
    let i7 ← glaze_lasting_samples.params.DEGREE * i6
    let (own, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_lasting.zq.Zq) v8 { start := i5, «end» := i7 }
    let i8 ← lift (UScalar.cast .U16 e)
    let a2 ← lift (core.num.U16.to_le_bytes i8)
    let s8 ← lift (Array.to_slice a2)
    let s9 ← lift (Array.to_slice a1)
    let s10 ← lift (Array.to_slice (Array.make 2#usize [ s8, s9 ]))
    let own1 ←
      glaze_lasting.pairs.Pairs.add_zero_q p (Rust.toStr "glaze-levers/product") s10
        own
    let c1 ←
      session.Session.constants
        {
          pairs := p,
          plan :=
            {
              «class» := c,
              samples := i,
              products := v,
              last := i1,
              groups := i2
            },
          load := l,
          sid := a,
          weighed := a1,
          stage := i3,
          draws := o,
          vectors := v1,
          weights := v2,
          keyed := s,
          rest := s1,
          ct := v3,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v4,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v5,
          tags := v6,
          keys := v7,
          verdict := s7,
          spent := i4
        }
    let mask ←
      glaze_lasting.draws.Draws.chain draws (Rust.toStr "pm") e c1.product
        glaze_lasting_samples.params.DEGREE
    let (sent1, kept1) ←
      session.Session.multiply_loop0_loop0
        { start := 0#usize, «end» := glaze_lasting_samples.params.DEGREE } bits
        sent kept own1 mask
    let v9 := index_mut_back own1
    let x1 := deref_mut_back v9
    ok (cont (iter1, x1, sent1, kept1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiply]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.multiply_loop0
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (c : class.Class) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i4 : Std.U64)
  (draws : glaze_lasting.draws.Draws) (bits : Std.U32)
  (x : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (sent : alloc.vec.Vec Std.U64)
  (kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec Std.U64) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, x1, sent1, kept1) => session.Session.multiply_loop0.body p c i
      v i1 i2 l a a1 i3 o v1 v2 s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 v5 v6 v7 s7 i4
      draws bits iter1 x1 sent1 kept1)
    (iter, x, sent, kept)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiply]: loop body 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.multiply_loop1.body
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some x =>
    let i ← x / glaze_lasting_samples.params.DEGREE
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) v i
    let slot ← x % glaze_lasting_samples.params.DEGREE
    let a1 ← Array.index_usize a 0#usize
    let b ← Array.index_usize a 1#usize
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 x
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← glaze_lasting_samples.params.DEGREE * a1
    let i2 ← i1 + slot
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i3 ← glaze_lasting_samples.params.DEGREE * b
    let i4 ← i3 + slot
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 i4
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (v4, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v4 x
    let v5 := index_mut_back f4
    let kept1 := deref_mut_back v5
    ok (cont (iter1, kept1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiply]: loop 2:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.multiply_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, kept1) => session.Session.multiply_loop1.body v s iter1 kept1)
    (iter, kept)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiply]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.multiply
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 6#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self1.verdict
    let i ← Array.index_usize a 1#usize
    let r1 ← session.Session.passed self1 loaded i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) self1.verdict
      let i1 ← Array.index_usize a1 0#usize
      let r2 ←
        glaze_lasting.error.check glaze_lasting.error.Abort.Early (i1 = 0#u64)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (o, o1) := core.option.Option.take self1.draws
        let r3 ← core.option.Option.ok_or o glaze_lasting.error.Abort.State
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i2 ← glaze_lasting.pairs.Pairs.len self1.pairs
          let bits ← session.carry_bits i2
          let x ← session.Session.crossed { self1 with draws := o1 } loaded
          let (v, deref_mut_back) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) x
          let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
          let s1 ← ring.backward s
          let v1 := deref_mut_back1 s1
          let x1 := deref_mut_back v1
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) x1
          let i3 := alloc.vec.Vec.len v2
          let sent := alloc.vec.Vec.with_capacity Std.U64 i3
          let v3 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) x1
          let i4 := alloc.vec.Vec.len v3
          let v4 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i4
          let kept ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
          let i5 := alloc.vec.Vec.len self1.plan.products
          let (sent1, kept1) ←
            session.Session.multiply_loop0 { start := 0#usize, «end» := i5 }
              self1.pairs self1.plan.class self1.plan.samples
              self1.plan.products self1.plan.last self1.plan.groups self1.load
              self1.sid self1.weighed self1.stage o1 self1.vectors
              self1.weights self1.keyed self1.rest self1.ct self1.phase
              self1.slots self1.products self1.y self1.z self1.matrix
              self1.early self1.pads self1.held self1.tags self1.keys
              self1.verdict self1.spent val bits x1 sent kept
          let (v5, deref_mut_back2) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) kept1
          let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
          let s3 ← moulin_core.ntt.forward_each s2
          let v6 := deref_mut_back3 s3
          let kept2 := deref_mut_back2 v6
          let v7 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) kept2
          let i6 := alloc.vec.Vec.len v7
          let kept3 ←
            session.Session.multiply_loop1 { start := 0#usize, «end» := i6 }
              self1.plan.products self1.slots kept2
          let s4 := alloc.vec.Vec.deref sent1
          ct.open_slice core.marker.CopyU64 s4
          let i7 := alloc.vec.Vec.len self1.plan.products
          let v8 ← session.elements i7 bits
          let s5 := alloc.vec.Vec.deref sent1
          let out ←
            moulin_core.pack.Vector.write_words v8 (alloc.vec.Vec.new Std.U8)
              s5
          let s6 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I64.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.I64)
          ok (core.result.Result.Ok out,
            {
              self1
                with
                stage := 7#u8,
                draws := o1,
                ct := (alloc.vec.Vec.new glaze_lasting.zq.Zq),
                phase := s6,
                products := kept3
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          ok (r4, { self1 with draws := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiplied]: loop body 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.session.Session.multiplied_loop.body
  (rank : Std.Usize) (signers : Std.Usize)
  (off : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some x =>
    let i ← x / glaze_lasting_samples.params.DEGREE
    let i1 ← signers * i
    let i2 ← rank + i1
    let i3 ← glaze_lasting_samples.params.DEGREE * i2
    let i4 ← x % glaze_lasting_samples.params.DEGREE
    let «at» ← i3 + i4
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v «at»
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) off x
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 «at»
    let v2 := index_mut_back f2
    let s1 := deref_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiplied]: loop 0:
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.session.Session.multiplied_loop
  (iter : core.ops.range.Range Std.Usize) (rank : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (signers : Std.Usize) (off : alloc.vec.Vec moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1) => session.Session.multiplied_loop.body rank signers off
      iter1 s1)
    (iter, s)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::multiplied]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.multiplied
  (self : session.Session) (carries : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    session.Session)
  := do
  let (r, self1) ← session.Session.turn self 7#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let signers ← glaze_lasting.pairs.Pairs.len self1.pairs
    let v ← session.carry_form self1.plan signers self1.pairs.place
    let i ← signers + 1#usize
    let r1 ← session.Session.own_rank v carries i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let off ← session.carried s
      let i1 := alloc.vec.Vec.len off
      let s1 ←
        session.Session.multiplied_loop { start := 0#usize, «end» := i1 }
          self1.pairs.place self1.products signers off
      ok (core.result.Result.Ok (),
        { self1 with stage := session.READY, products := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::products]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.impl.products
  (self : session.Session) : Result (Slice moulin_core.field.Fp) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.products
  ok (alloc.vec.Vec.deref v)

/-- [glaze_lasting_levers::session::{glaze_lasting_levers::session::Session}::erase_products]:
    Source: 'glaze/lasting-levers/src/session.rs' -/
def _root_.glaze_lasting_levers.session.Session.erase_products
  (self : session.Session) : Result session.Session := do
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.products
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    core.slice.Slice.fill moulin_core.field.Fp.Insts.CoreCloneClone s
      moulin_core.field.Fp.ZERO
  let v1 := deref_mut_back1 s1
  let s2 := deref_mut_back v1
  ok { self with products := s2 }

end glaze_lasting_levers
