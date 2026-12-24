-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygenCoordinator.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.TripleEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- Trait implementation: [core::option::{impl core::default::Default for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.nunatak_stateless.core.option.Option.Insts.CoreDefaultDefault (T : Type) :
  core.default.Default (Option T) := {
  default := core.option.Option.Insts.CoreDefaultDefault.default T
}

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::windows_sent]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.windows_sent
  (self : keygen.coordinator.Coordinator) (round : Std.Usize) («with» : Bool) :
  Result (alloc.vec.Vec engine.Window)
  := do
  if «with»
  then
    let v ← Array.index_usize self.circuit.windows round
    alloc.vec.CloneVec.clone engine.Window.Insts.CoreCloneClone v
  else ok (alloc.vec.Vec.new engine.Window)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::all_windows]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.all_windows
  (self : keygen.coordinator.Coordinator) :
  Result (alloc.vec.Vec engine.Window)
  := do
  let v ← Array.index_usize self.circuit.windows 0#usize
  let w ← alloc.vec.CloneVec.clone engine.Window.Insts.CoreCloneClone v
  let v1 ← Array.index_usize self.circuit.windows 1#usize
  let s := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice engine.Window.Insts.CoreCloneClone w s

/-- [nunatak_stateless::keygen::coordinator::member]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.member_loop.body
  (windows : Slice engine.Window) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    if found
    then ok (cont (iter1, true))
    else
      let w ← Slice.index_usize windows k
      let found1 ← engine.Window.has w j
      ok (cont (iter1, found1))

/-- [nunatak_stateless::keygen::coordinator::member]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.member_loop
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (j : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => keygen.coordinator.member_loop.body windows j iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::keygen::coordinator::member]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.member
  (windows : Slice engine.Window) (j : Std.Usize) : Result Bool := do
  let i := Slice.len windows
  keygen.coordinator.member_loop { start := 0#usize, «end» := i } windows j
    false

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::points_due]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.points_due
  (self : keygen.coordinator.Coordinator) (round : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let b ← Array.index_usize self.circuit.stands round
  if b
  then ok false
  else
    let v ← Array.index_usize self.circuit.windows round
    let s := alloc.vec.Vec.deref v
    let b1 ← keygen.coordinator.member s j
    if b1
    then
      let a ← Array.index_usize self.circuit.points round
      let o ← Array.index_usize a j
      ok (core.option.Option.is_none o)
    else ok false

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_points]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.keep_points
  (self : keygen.coordinator.Coordinator) (round : Std.Usize) (j : Std.Usize)
  («with» : Bool) (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result keygen.coordinator.Coordinator
  := do
  if «with»
  then
    let b ← keygen.coordinator.circuit.Coordinator.points_due self round j
    if b
    then
      let _ ← Array.index_usize self.circuit.points round
      massert (j < 4#usize)
      let (a, index_mut_back) ← Array.index_mut_usize self.circuit.points round
      let (o, index_mut_back1) ← Array.index_mut_usize a j
      let a1 := index_mut_back1 o
      let a2 := index_mut_back a1
      let (a3, index_mut_back2) ← Array.index_mut_usize a2 round
      let a4 ← Array.update a3 j (some points)
      let a5 := index_mut_back2 a4
      ok
        {
          self
            with
            moved := true, circuit := { self.circuit with points := a5 }
        }
    else ok self
  else ok self

/-- [nunatak_stateless::keygen::coordinator::first_signatures]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.first_signatures_loop.body
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← Array.index_usize sigs j
    match o1 with
    | none => ok (cont (iter1, out))
    | some s =>
      let i := alloc.vec.Vec.len out
      if i < count
      then
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 s
        let out1 ← alloc.vec.Vec.push out (j, v)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::coordinator::first_signatures]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.first_signatures_loop
  (iter : core.ops.range.Range Std.Usize)
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (count : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => keygen.coordinator.first_signatures_loop.body sigs
      count iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::first_signatures]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.first_signatures
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  keygen.coordinator.first_signatures_loop
    { start := 0#usize, «end» := params.PARTIES } sigs count (alloc.vec.Vec.new
    (Std.Usize × (alloc.vec.Vec Std.U8)))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::certify]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.certify
  (self : keygen.coordinator.Coordinator) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let b := core.option.Option.is_none self.chosen.certificate
  if b
  then
    if self.chosen.bound
    then ok (true, self)
    else
      let i ← keygen.seeds.QUORUM
      let accepts ← keygen.coordinator.first_signatures self.chosen.accepts i
      let s := alloc.vec.Vec.deref self.key
      let s1 := alloc.vec.Vec.deref self.secret
      let r ← keygen.seeds.Certificate.make self.pi self.lambda accepts s s1
      match r with
      | core.result.Result.Ok c =>
        ok (true,
          { self with chosen := { self.chosen with certificate := (some c) } })
      | core.result.Result.Err _ => ok (false, self)
  else ok (true, self)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::cap_levels]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.cap_levels_loop.body
  (level : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← Array.index_usize self.level j
    if i > level
    then
      let a ← Array.update self.level j level
      let i1 ← Array.index_usize a j
      let a1 ← Array.update self.best j i1
      ok (cont (iter1, { self with level := a, best := a1 }))
    else
      let i1 ← Array.index_usize self.level j
      let a ← Array.update self.best j i1
      ok (cont (iter1, { self with best := a }))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::cap_levels]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.cap_levels_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (level : Std.U8) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => keygen.coordinator.Coordinator.cap_levels_loop.body
      level iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::cap_levels]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.cap_levels
  (self : keygen.coordinator.Coordinator) (level : Std.U8) :
  Result keygen.coordinator.Coordinator
  := do
  keygen.coordinator.Coordinator.cap_levels_loop
    { start := 0#usize, «end» := params.PARTIES } self level

/-- [nunatak_stateless::keygen::coordinator::open_one]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.open_one
  (w : engine.Window)
  (points : Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  («at» : Array Std.Usize 4#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a ← Array.index_usize w.parties 0#usize
  let b ← Array.index_usize w.parties 1#usize
  let c ← Array.index_usize w.parties 2#usize
  let o ← Array.index_usize points a
  let o1 ← Array.index_usize points b
  let o2 ← Array.index_usize points c
  match o with
  | none => let i ← w.hi - w.lo
            alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  | some x =>
    match o1 with
    | none =>
      let i ← w.hi - w.lo
      alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    | some y =>
      match o2 with
      | none =>
        let i ← w.hi - w.lo
        alloc.vec.from_elem core.clone.CloneU32 0#u32 i
      | some z =>
        let i ← Array.index_usize «at» a
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) x i
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U32) v ()
        let i1 ← Array.index_usize «at» b
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) y i1
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U32) v1 ()
        let i2 ← Array.index_usize «at» c
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) z i2
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U32) v2 ()
        engine.open_window w (Array.make 3#usize [ s, s1, s2 ])

/-- [nunatak_stateless::keygen::coordinator::open_all]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.open_all_loop0_loop0.body
  (a : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  (seen : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some e =>
    let i ← Array.index_usize a e
    let i1 ← Array.index_usize seen i
    let i2 ← i1 + 1#usize
    let a1 ← Array.update seen i i2
    ok (cont (iter1, a1))

/-- [nunatak_stateless::keygen::coordinator::open_all]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.open_all_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (seen : Array Std.Usize 4#usize)
  (a : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, seen1) => keygen.coordinator.open_all_loop0_loop0.body a iter1
      seen1)
    (iter, seen)

/-- [nunatak_stateless::keygen::coordinator::open_all]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.open_all_loop0.body
  (windows : Slice engine.Window)
  (points : Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (seen : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (Array Std.Usize 4#usize)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let w ← Slice.index_usize windows k
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) out { start := w.lo, «end» := w.hi }
    let v ← keygen.coordinator.open_one w points seen
    let s1 := alloc.vec.Vec.deref v
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let out1 := index_mut_back s2
    let seen1 ←
      keygen.coordinator.open_all_loop0_loop0
        { start := 0#usize, «end» := 3#usize } seen w.parties
    ok (cont (iter1, out1, seen1))

/-- [nunatak_stateless::keygen::coordinator::open_all]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.open_all_loop0
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (points : Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  (out : alloc.vec.Vec Std.U32) (seen : Array Std.Usize 4#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, seen1) => keygen.coordinator.open_all_loop0.body windows
      points iter1 out1 seen1)
    (iter, out, seen)

/-- [nunatak_stateless::keygen::coordinator::open_all]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.open_all
  (windows : Slice engine.Window)
  (points : Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 keygen.key.VALUES
  let seen := Array.repeat 4#usize 0#usize
  let i := Slice.len windows
  keygen.coordinator.open_all_loop0 { start := 0#usize, «end» := i } windows
    points out seen

/-- [nunatak_stateless::keygen::coordinator::ACCEPTED]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.ACCEPTED : Std.U8 := 1#u8

/-- [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Check}::default]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Check.Insts.CoreDefaultDefault.default
  : Result keygen.coordinator.Check := do
  let a ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault (engine.Proof × (Array
      (Array Std.U8 32#usize) 4#usize)))
  let a1 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault (alloc.vec.Vec Std.U8))
  let a2 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize Bool.Insts.CoreDefaultDefault)
  let a3 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault ((alloc.vec.Vec Std.U32) ×
      (Array (Array Std.U8 32#usize) 4#usize)))
  let a4 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      3#usize Bool.Insts.CoreDefaultDefault)
  let b ← core.default.DefaultBool.default
  ok
    {
      proofs := a,
      sigs := a1,
      waits := a2,
      ends := a3,
      again := a4,
      passed := b
    }

/-- [nunatak_stateless::keygen::coordinator::COMMITTED]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.COMMITTED : Std.U8 := 2#u8

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_round]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.drop_round
  (self : keygen.coordinator.Coordinator) (round : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  massert (round < 2#usize)
  let (v, index_mut_back) ← Array.index_mut_usize self.circuit.windows round
  let a := index_mut_back v
  let a1 ← Array.update a round (alloc.vec.Vec.new engine.Window)
  massert (round < 2#usize)
  let (a2, index_mut_back1) ← Array.index_mut_usize self.circuit.points round
  let a3 := index_mut_back1 a2
  let a4 ←
    Array.update a3 round (Array.make 4#usize [ none, none, none, none ] :
      Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  let a5 ← Array.update self.circuit.stands round false
  let c ← keygen.coordinator.Check.Insts.CoreDefaultDefault.default
  keygen.coordinator.Coordinator.cap_levels
    {
      self
        with
        circuit :=
          {
            self.circuit
              with
              windows := a1, points := a4, stands := a5, check := c
          }
    } keygen.coordinator.COMMITTED

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::open_round]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.open_round_loop.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen)
  (a17 : Array (alloc.vec.Vec engine.Window) 2#usize)
  (a18 : Array (Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  2#usize) (a19 : Array (alloc.vec.Vec Std.U32) 2#usize)
  (a20 : Array Bool 2#usize) (b3 : Bool) (b4 : Bool)
  (c1 : keygen.coordinator.Check)
  (a21 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize)
  (a22 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize) (a23 : Array (Array Bool 4#usize) 2#usize)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (a24 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v6 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (round : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ready : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ready)
  | some j =>
    if ready
    then
      let b5 ←
        keygen.coordinator.circuit.Coordinator.points_due
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt := d,
            chosen := c,
            circuit :=
              {
                windows := a17,
                points := a18,
                opened := a19,
                stands := a20,
                trusted := b3,
                bare := b4,
                check := c1,
                cubes := a21,
                tees := a22,
                on_line := a23,
                o3 := v4,
                tee := v5,
                finals := a24
              },
            ending := e,
            rounds := i,
            refusals := v6,
            stamps := s2,
            counts := c2
          } round j
      ok (cont (iter1, ¬ b5))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::open_round]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.open_round_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen)
  (a17 : Array (alloc.vec.Vec engine.Window) 2#usize)
  (a18 : Array (Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  2#usize) (a19 : Array (alloc.vec.Vec Std.U32) 2#usize)
  (a20 : Array Bool 2#usize) (b3 : Bool) (b4 : Bool)
  (c1 : keygen.coordinator.Check)
  (a21 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize)
  (a22 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize) (a23 : Array (Array Bool 4#usize) 2#usize)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (a24 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v6 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (round : Std.Usize) (ready : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ready1) =>
      keygen.coordinator.circuit.Coordinator.open_round_loop.body a a1 v v1 v2
      s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d c
      a17 a18 a19 a20 b3 b4 c1 a21 a22 a23 v4 v5 a24 e i v6 s2 c2 round iter1
      ready1)
    (iter, ready)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::open_round]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.open_round
  (self : keygen.coordinator.Coordinator) (round : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let b ← Array.index_usize self.circuit.stands round
  let ready : Bool ←
    if b
    then ok false
    else
      do
      let v ← Array.index_usize self.circuit.windows round
      let b1 ← alloc.vec.Vec.is_empty Global v
      ok (¬ b1)
  let ready1 ←
    keygen.coordinator.circuit.Coordinator.open_round_loop
      { start := 0#usize, «end» := params.PARTIES } self.ids self.pi 
      self.key self.secret self.coordinators self.stage self.paused self.asked
      self.sent self.sent_whole self.replies self.shown self.shown_version
      self.marks_due self.took_over self.marks self.named self.open self.whole
      self.misses self.fails self.level self.best self.moved self.idle
      self.lambda self.dealt self.chosen self.circuit.windows
      self.circuit.points self.circuit.opened self.circuit.stands
      self.circuit.trusted self.circuit.bare self.circuit.check
      self.circuit.cubes self.circuit.tees self.circuit.on_line self.circuit.o3
      self.circuit.tee self.circuit.finals self.ending self.rounds
      self.refusals self.stamps self.counts round ready
  if ready1
  then
    if round = 1#usize
    then
      let b1 ← Array.index_usize self.circuit.stands 0#usize
      if b1
      then
        let (b2, self1) ← keygen.coordinator.circuit.Coordinator.certify self
        if b2
        then
          let v ← Array.index_usize self1.circuit.windows round
          let s := alloc.vec.Vec.deref v
          let a ← Array.index_usize self1.circuit.points round
          let opened ← keygen.coordinator.open_all s a
          let v1 ← Array.index_usize self1.circuit.opened round
          let other ←
            alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 opened
              v1
          let a1 ←
            if other
            then
              do
              let v2 ← Array.index_usize self1.circuit.opened round
              let b3 ← alloc.vec.Vec.is_empty Global v2
              if b3
              then ok self1.open
              else
                let a2 := Array.repeat 16#usize false
                ok (Array.repeat 4#usize a2)
            else ok self1.open
          let self2 ←
            if other
            then
              if round = 0#usize
              then
                do
                let self3 ←
                  keygen.coordinator.circuit.Coordinator.drop_round
                    { self1 with «open» := a1 } 1#usize
                massert (1#usize < 2#usize)
                let (v2, index_mut_back) ←
                  Array.index_mut_usize self3.circuit.opened 1#usize
                let a2 := index_mut_back v2
                let a3 ← Array.update a2 1#usize (alloc.vec.Vec.new Std.U32)
                keygen.coordinator.Coordinator.cap_levels
                  { self3 with circuit := { self3.circuit with opened := a3 } }
                  keygen.coordinator.ACCEPTED
              else ok { self1 with «open» := a1 }
            else ok { self1 with «open» := a1 }
          massert (round < 2#usize)
          let (v2, index_mut_back) ←
            Array.index_mut_usize self2.circuit.opened round
          let a2 := index_mut_back v2
          let a3 ← Array.update a2 round opened
          let a4 ← Array.update self2.circuit.stands round true
          ok
            {
              self2
                with
                chosen := { self2.chosen with shown := true },
                circuit := { self2.circuit with opened := a3, stands := a4 }
            }
        else ok self1
      else ok self
    else
      let (b1, self1) ← keygen.coordinator.circuit.Coordinator.certify self
      if b1
      then
        let v ← Array.index_usize self1.circuit.windows round
        let s := alloc.vec.Vec.deref v
        let a ← Array.index_usize self1.circuit.points round
        let opened ← keygen.coordinator.open_all s a
        let v1 ← Array.index_usize self1.circuit.opened round
        let other ←
          alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 opened v1
        let a1 ←
          if other
          then
            do
            let v2 ← Array.index_usize self1.circuit.opened round
            let b2 ← alloc.vec.Vec.is_empty Global v2
            if b2
            then ok self1.open
            else
              let a2 := Array.repeat 16#usize false
              ok (Array.repeat 4#usize a2)
          else ok self1.open
        let self2 ←
          if other
          then
            if round = 0#usize
            then
              do
              let self3 ←
                keygen.coordinator.circuit.Coordinator.drop_round
                  { self1 with «open» := a1 } 1#usize
              massert (1#usize < 2#usize)
              let (v2, index_mut_back) ←
                Array.index_mut_usize self3.circuit.opened 1#usize
              let a2 := index_mut_back v2
              let a3 ← Array.update a2 1#usize (alloc.vec.Vec.new Std.U32)
              keygen.coordinator.Coordinator.cap_levels
                { self3 with circuit := { self3.circuit with opened := a3 } }
                keygen.coordinator.ACCEPTED
            else ok { self1 with «open» := a1 }
          else ok { self1 with «open» := a1 }
        massert (round < 2#usize)
        let (v2, index_mut_back) ←
          Array.index_mut_usize self2.circuit.opened round
        let a2 := index_mut_back v2
        let a3 ← Array.update a2 round opened
        let a4 ← Array.update self2.circuit.stands round true
        ok
          {
            self2
              with
              chosen := { self2.chosen with shown := true },
              circuit := { self2.circuit with opened := a3, stands := a4 }
          }
      else ok self1
  else ok self

/-- [nunatak_stateless::keygen::coordinator::signers]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.signers_loop.body
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some j =>
    let o1 ← Array.index_usize sigs j
    let b := core.option.Option.is_some o1
    if b
    then let n1 ← n + 1#usize
         ok (cont (iter1, n1))
    else ok (cont (iter1, n))

/-- [nunatak_stateless::keygen::coordinator::signers]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.signers_loop
  (iter : core.ops.range.Range Std.Usize)
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (n : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, n1) => keygen.coordinator.signers_loop.body sigs iter1 n1)
    (iter, n)

/-- [nunatak_stateless::keygen::coordinator::signers]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.signers
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result Std.Usize
  := do
  keygen.coordinator.signers_loop { start := 0#usize, «end» := params.PARTIES }
    sigs 0#usize

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::certificate_sent]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.certificate_sent
  (self : keygen.coordinator.Coordinator) :
  Result (Option keygen.seeds.Certificate)
  := do
  let i ← keygen.coordinator.signers self.chosen.commits
  let i1 ← keygen.seeds.COMMITS
  if i >= i1
  then ok none
  else
    core.option.Option.Insts.CoreCloneClone.clone (core.core.clone.CloneBox
      keygen.seeds.Certificate.Insts.CoreCloneClone) self.chosen.certificate

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::paired]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.paired
  (self : keygen.coordinator.Coordinator) (a : Std.Usize) (b : Std.Usize)
  (cubes : Bool) :
  Result Bool
  := do
  let a1 ← Array.index_usize self.dealt.unseen a
  let b1 ← Array.index_usize a1 b
  let handed : Bool ←
    if b1
    then ok false
    else
      do
      let a2 ← Array.index_usize self.dealt.unseen b
      let b2 ← Array.index_usize a2 a
      ok (¬ b2)
  let a2 ← Array.index_usize self.dealt.items a
  let v ← Array.index_usize a2 b
  let b2 ← alloc.vec.Vec.is_empty Global v
  if b2
  then ok false
  else
    let a3 ← Array.index_usize self.dealt.items b
    let v1 ← Array.index_usize a3 a
    let b3 ← alloc.vec.Vec.is_empty Global v1
    if b3
    then ok false
    else if handed
         then ok true
         else ok (¬ cubes)

/-- [nunatak_stateless::keygen::coordinator::KEYED]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.KEYED : Std.U8 := 6#u8

/-- [nunatak_stateless::keygen::coordinator::ENDED]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.ENDED : Std.U8 := 4#u8

/-- [nunatak_stateless::keygen::coordinator::NEW]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.NEW : Std.U8 := 0#u8

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::opening_request]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.opening_request_loop.body
  (a : Array (Array Bool 4#usize) 2#usize) (j : Std.Usize) (step : Std.Usize)
  (vectors : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize) (iter : core.ops.range.Range Std.Usize)
  (tags1 : Array (Array Std.U8 32#usize) 4#usize)
  (other : Option (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize) × (Option (Std.Usize × (alloc.vec.Vec Std.U32))))
    ((Array (Array Std.U8 32#usize) 4#usize) × (Option (Std.Usize ×
    (alloc.vec.Vec Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags1, other))
  | some i =>
    let o1 ← Array.index_usize vectors i
    match o1 with
    | none => ok (cont (iter1, tags1, other))
    | some p =>
      let (v, t) := p
      let a1 ← Array.index_usize t j
      let (_, index_mut_back) ← Array.index_mut_usize tags1 i
      if i != j
      then
        let b := core.option.Option.is_none other
        if b
        then
          let a2 ← Array.index_usize a step
          let b1 ← Array.index_usize a2 i
          if b1
          then
            let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
            let a3 := index_mut_back a1
            ok (cont (iter1, a3, some (i, v1)))
          else let a3 := index_mut_back a1
               ok (cont (iter1, a3, other))
        else let a2 := index_mut_back a1
             ok (cont (iter1, a2, other))
      else let a2 := index_mut_back a1
           ok (cont (iter1, a2, other))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::opening_request]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.opening_request_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Bool 4#usize) 2#usize) (j : Std.Usize) (step : Std.Usize)
  (vectors : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize) (tags1 : Array (Array Std.U8 32#usize) 4#usize)
  (other : Option (Std.Usize × (alloc.vec.Vec Std.U32))) :
  Result ((Array (Array Std.U8 32#usize) 4#usize) × (Option (Std.Usize ×
    (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, tags2, other1) =>
      keygen.coordinator.circuit.Coordinator.opening_request_loop.body a j step
      vectors iter1 tags2 other1)
    (iter, tags1, other)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::opening_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.opening_request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (step : Std.Usize) :
  Result (Option keygen.wire.Request)
  := do
  let vectors ←
    if step = 0#usize
    then ok self.circuit.cubes
    else ok self.circuit.tees
  let a := Array.repeat 32#usize 0#u8
  let tags1 := Array.repeat 4#usize a
  let (tags2, other) ←
    keygen.coordinator.circuit.Coordinator.opening_request_loop
      { start := 0#usize, «end» := params.PARTIES } self.circuit.on_line j step
      vectors tags1 none
  match other with
  | none => ok none
  | some vector =>
    if step = 0#usize
    then ok (some (keygen.wire.Request.Key vector tags2))
    else ok (some (keygen.wire.Request.Final vector tags2))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::waits]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.waits_loop.body
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (waits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done waits)
  | some h =>
    if waits
    then ok (cont (iter1, true))
    else
      let a ← Array.index_usize self.circuit.check.waits j
      let b ← Array.index_usize a h
      if b
      then
        let o1 ← Array.index_usize self.circuit.check.sigs h
        let waits1 := core.option.Option.is_none o1
        ok (cont (iter1, waits1))
      else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::waits]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.waits_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (waits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, waits1) =>
      keygen.coordinator.circuit.Coordinator.waits_loop.body self j iter1
      waits1)
    (iter, waits)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::waits]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.waits
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) : Result Bool := do
  keygen.coordinator.circuit.Coordinator.waits_loop
    { start := 0#usize, «end» := params.PARTIES } self j false

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::prover]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.prover
  (self : keygen.coordinator.Coordinator) (h : Std.Usize) : Result Bool := do
  let v ← Array.index_usize self.circuit.windows 0#usize
  let s := alloc.vec.Vec.deref v
  let b ← keygen.coordinator.member s h
  if b
  then ok true
  else
    let v1 ← Array.index_usize self.circuit.windows 1#usize
    let s1 := alloc.vec.Vec.deref v1
    keygen.coordinator.member s1 h

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::all_proofs]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.all_proofs_loop.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen)
  (a17 : Array (alloc.vec.Vec engine.Window) 2#usize)
  (a18 : Array (Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  2#usize) (a19 : Array (alloc.vec.Vec Std.U32) 2#usize)
  (a20 : Array Bool 2#usize) (b3 : Bool) (b4 : Bool)
  (c1 : keygen.coordinator.Check)
  (a21 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize)
  (a22 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize) (a23 : Array (Array Bool 4#usize) 2#usize)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (a24 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v6 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some h =>
    if all
    then
      let b5 ←
        keygen.coordinator.circuit.Coordinator.prover
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt := d,
            chosen := c,
            circuit :=
              {
                windows := a17,
                points := a18,
                opened := a19,
                stands := a20,
                trusted := b3,
                bare := b4,
                check := c1,
                cubes := a21,
                tees := a22,
                on_line := a23,
                o3 := v4,
                tee := v5,
                finals := a24
              },
            ending := e,
            rounds := i,
            refusals := v6,
            stamps := s2,
            counts := c2
          } h
      if b5
      then
        let o1 ← Array.index_usize c1.proofs h
        let all1 := core.option.Option.is_some o1
        ok (cont (iter1, all1))
      else ok (cont (iter1, true))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::all_proofs]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.all_proofs_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen)
  (a17 : Array (alloc.vec.Vec engine.Window) 2#usize)
  (a18 : Array (Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  2#usize) (a19 : Array (alloc.vec.Vec Std.U32) 2#usize)
  (a20 : Array Bool 2#usize) (b3 : Bool) (b4 : Bool)
  (c1 : keygen.coordinator.Check)
  (a21 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize)
  (a22 : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8
  32#usize) 4#usize))) 4#usize) (a23 : Array (Array Bool 4#usize) 2#usize)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (a24 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v6 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) =>
      keygen.coordinator.circuit.Coordinator.all_proofs_loop.body a a1 v v1 v2
      s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d c
      a17 a18 a19 a20 b3 b4 c1 a21 a22 a23 v4 v5 a24 e i v6 s2 c2 iter1 all1)
    (iter, all)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::all_proofs]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.all_proofs
  (self : keygen.coordinator.Coordinator) : Result Bool := do
  let b ← Array.index_usize self.circuit.stands 0#usize
  let all : Bool ←
    if b
    then Array.index_usize self.circuit.stands 1#usize
    else ok false
  keygen.coordinator.circuit.Coordinator.all_proofs_loop
    { start := 0#usize, «end» := params.PARTIES } self.ids self.pi self.key
    self.secret self.coordinators self.stage self.paused self.asked self.sent
    self.sent_whole self.replies self.shown self.shown_version self.marks_due
    self.took_over self.marks self.named self.open self.whole self.misses
    self.fails self.level self.best self.moved self.idle self.lambda 
    self.dealt self.chosen self.circuit.windows self.circuit.points
    self.circuit.opened self.circuit.stands self.circuit.trusted
    self.circuit.bare self.circuit.check self.circuit.cubes self.circuit.tees
    self.circuit.on_line self.circuit.o3 self.circuit.tee self.circuit.finals
    self.ending self.rounds self.refusals self.stamps self.counts all

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::next_step]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.next_step
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (Option keygen.coordinator.Ask)
  := do
  let level ← Array.index_usize self.level j
  let b ← alloc.vec.Vec.is_empty Global self.chosen.list
  if b
  then ok none
  else
    if level = keygen.coordinator.NEW
    then
      let b1 ← Array.index_usize self.chosen.missing j
      if b1
      then
        let b2 ← Array.index_usize self.dealt.fresh j
        if b2
        then
          let i ← keygen.coordinator.signers self.circuit.finals
          if i > keygen.seeds.FAULTS
          then
            let last : Bool ←
              if level = keygen.coordinator.KEYED
              then
                do
                let b3 ← Array.index_usize self.whole j
                if b3
                then ok false
                else
                  let o ←
                    keygen.coordinator.circuit.Coordinator.opening_request self
                      j 1#usize
                  ok (core.option.Option.is_some o)
              else ok false
            let o ← Array.index_usize self.circuit.finals j
            let b3 := core.option.Option.is_some o
            if b3
            then ok none
            else
              if last
              then ok (some keygen.coordinator.Ask.Final)
              else ok (some keygen.coordinator.Ask.Repair)
          else
            if level = keygen.coordinator.NEW
            then
              let b3 ← Array.index_usize self.circuit.stands 0#usize
              if b3
              then ok (some (keygen.coordinator.Ask.List false))
              else
                let v ← Array.index_usize self.circuit.windows 0#usize
                let b4 ← alloc.vec.Vec.is_empty Global v
                ok (some (keygen.coordinator.Ask.List (¬ b4)))
            else
              let b3 ←
                keygen.coordinator.circuit.Coordinator.points_due self 0#usize
                  j
              if b3
              then
                let b4 ← Array.index_usize self.circuit.stands 0#usize
                if b4
                then ok (some (keygen.coordinator.Ask.List false))
                else
                  let v ← Array.index_usize self.circuit.windows 0#usize
                  let b5 ← alloc.vec.Vec.is_empty Global v
                  ok (some (keygen.coordinator.Ask.List (¬ b5)))
              else
                let b4 ← Array.index_usize self.circuit.stands 0#usize
                if b4
                then
                  let v ← Array.index_usize self.circuit.windows 1#usize
                  let b5 ← alloc.vec.Vec.is_empty Global v
                  if b5
                  then ok none
                  else
                    if level = keygen.coordinator.ACCEPTED
                    then
                      let b6 ← Array.index_usize self.circuit.stands 1#usize
                      ok (some (keygen.coordinator.Ask.Commit (¬ b6)))
                    else
                      let b6 ←
                        keygen.coordinator.circuit.Coordinator.points_due self
                          1#usize j
                      if b6
                      then
                        let b7 ← Array.index_usize self.circuit.stands 1#usize
                        ok (some (keygen.coordinator.Ask.Commit (¬ b7)))
                      else
                        let b7 ← Array.index_usize self.circuit.stands 1#usize
                        if b7
                        then
                          if level >= keygen.coordinator.ENDED
                          then
                            let b8 ← Array.index_usize self.whole j
                            if b8
                            then
                              let b9 ←
                                keygen.coordinator.circuit.Coordinator.waits
                                  self j
                              if b9
                              then ok none
                              else
                                match level with
                                | 2#uscalar =>
                                  ok (some keygen.coordinator.Ask.Prove)
                                | 3#uscalar =>
                                  let b10 ←
                                    keygen.coordinator.circuit.Coordinator.all_proofs
                                      self
                                  if b10
                                  then
                                    let b11 ←
                                      keygen.coordinator.circuit.Coordinator.waits
                                        self j
                                    if b11
                                    then ok none
                                    else ok (some keygen.coordinator.Ask.Ends)
                                  else ok none
                                | 4#uscalar =>
                                  if self.circuit.check.passed
                                  then
                                    let i1 ←
                                      keygen.coordinator.signers
                                        self.chosen.commits
                                    let i2 ← keygen.seeds.COMMITS
                                    if i1 >= i2
                                    then ok (some keygen.coordinator.Ask.Cubes)
                                    else ok none
                                  else ok none
                                | 5#uscalar =>
                                  let b10 ←
                                    alloc.vec.Vec.is_empty Global
                                      self.circuit.o3
                                  if b10
                                  then ok none
                                  else ok (some keygen.coordinator.Ask.Key)
                                | 6#uscalar =>
                                  let b10 ←
                                    alloc.vec.Vec.is_empty Global
                                      self.circuit.tee
                                  if b10
                                  then ok none
                                  else ok (some keygen.coordinator.Ask.Final)
                                | _ => ok none
                            else
                              match level with
                              | 2#uscalar =>
                                ok (some keygen.coordinator.Ask.Prove)
                              | 3#uscalar =>
                                let b9 ←
                                  keygen.coordinator.circuit.Coordinator.all_proofs
                                    self
                                if b9
                                then
                                  let b10 ←
                                    keygen.coordinator.circuit.Coordinator.waits
                                      self j
                                  if b10
                                  then ok none
                                  else ok (some keygen.coordinator.Ask.Ends)
                                else ok none
                              | 4#uscalar =>
                                if self.circuit.check.passed
                                then
                                  let i1 ←
                                    keygen.coordinator.signers
                                      self.chosen.commits
                                  let i2 ← keygen.seeds.COMMITS
                                  if i1 >= i2
                                  then ok (some keygen.coordinator.Ask.Cubes)
                                  else ok none
                                else ok none
                              | 5#uscalar =>
                                let b9 ←
                                  alloc.vec.Vec.is_empty Global self.circuit.o3
                                if b9
                                then ok none
                                else ok (some keygen.coordinator.Ask.Key)
                              | 6#uscalar =>
                                let b9 ←
                                  alloc.vec.Vec.is_empty Global
                                    self.circuit.tee
                                if b9
                                then ok none
                                else ok (some keygen.coordinator.Ask.Final)
                              | _ => ok none
                          else
                            match level with
                            | 2#uscalar =>
                              ok (some keygen.coordinator.Ask.Prove)
                            | 3#uscalar =>
                              let b8 ←
                                keygen.coordinator.circuit.Coordinator.all_proofs
                                  self
                              if b8
                              then
                                let b9 ←
                                  keygen.coordinator.circuit.Coordinator.waits
                                    self j
                                if b9
                                then ok none
                                else ok (some keygen.coordinator.Ask.Ends)
                              else ok none
                            | 4#uscalar =>
                              if self.circuit.check.passed
                              then
                                let i1 ←
                                  keygen.coordinator.signers
                                    self.chosen.commits
                                let i2 ← keygen.seeds.COMMITS
                                if i1 >= i2
                                then ok (some keygen.coordinator.Ask.Cubes)
                                else ok none
                              else ok none
                            | 5#uscalar =>
                              let b8 ←
                                alloc.vec.Vec.is_empty Global self.circuit.o3
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Key)
                            | 6#uscalar =>
                              let b8 ←
                                alloc.vec.Vec.is_empty Global self.circuit.tee
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Final)
                            | _ => ok none
                        else ok none
                else ok none
        else
          if self.idle
          then
            let i ← keygen.coordinator.signers self.circuit.finals
            if i > keygen.seeds.FAULTS
            then
              let last : Bool ←
                if level = keygen.coordinator.KEYED
                then
                  do
                  let b3 ← Array.index_usize self.whole j
                  if b3
                  then ok false
                  else
                    let o ←
                      keygen.coordinator.circuit.Coordinator.opening_request
                        self j 1#usize
                    ok (core.option.Option.is_some o)
                else ok false
              let o ← Array.index_usize self.circuit.finals j
              let b3 := core.option.Option.is_some o
              if b3
              then ok none
              else
                if last
                then ok (some keygen.coordinator.Ask.Final)
                else ok (some keygen.coordinator.Ask.Repair)
            else
              if level = keygen.coordinator.NEW
              then
                let b3 ← Array.index_usize self.circuit.stands 0#usize
                if b3
                then ok (some (keygen.coordinator.Ask.List false))
                else
                  let v ← Array.index_usize self.circuit.windows 0#usize
                  let b4 ← alloc.vec.Vec.is_empty Global v
                  ok (some (keygen.coordinator.Ask.List (¬ b4)))
              else
                let b3 ←
                  keygen.coordinator.circuit.Coordinator.points_due self
                    0#usize j
                if b3
                then
                  let b4 ← Array.index_usize self.circuit.stands 0#usize
                  if b4
                  then ok (some (keygen.coordinator.Ask.List false))
                  else
                    let v ← Array.index_usize self.circuit.windows 0#usize
                    let b5 ← alloc.vec.Vec.is_empty Global v
                    ok (some (keygen.coordinator.Ask.List (¬ b5)))
                else
                  let b4 ← Array.index_usize self.circuit.stands 0#usize
                  if b4
                  then
                    let v ← Array.index_usize self.circuit.windows 1#usize
                    let b5 ← alloc.vec.Vec.is_empty Global v
                    if b5
                    then ok none
                    else
                      if level = keygen.coordinator.ACCEPTED
                      then
                        let b6 ← Array.index_usize self.circuit.stands 1#usize
                        ok (some (keygen.coordinator.Ask.Commit (¬ b6)))
                      else
                        let b6 ←
                          keygen.coordinator.circuit.Coordinator.points_due
                            self 1#usize j
                        if b6
                        then
                          let b7 ←
                            Array.index_usize self.circuit.stands 1#usize
                          ok (some (keygen.coordinator.Ask.Commit (¬ b7)))
                        else
                          let b7 ←
                            Array.index_usize self.circuit.stands 1#usize
                          if b7
                          then
                            if level >= keygen.coordinator.ENDED
                            then
                              let b8 ← Array.index_usize self.whole j
                              if b8
                              then
                                let b9 ←
                                  keygen.coordinator.circuit.Coordinator.waits
                                    self j
                                if b9
                                then ok none
                                else
                                  match level with
                                  | 2#uscalar =>
                                    ok (some keygen.coordinator.Ask.Prove)
                                  | 3#uscalar =>
                                    let b10 ←
                                      keygen.coordinator.circuit.Coordinator.all_proofs
                                        self
                                    if b10
                                    then
                                      let b11 ←
                                        keygen.coordinator.circuit.Coordinator.waits
                                          self j
                                      if b11
                                      then ok none
                                      else
                                        ok (some keygen.coordinator.Ask.Ends)
                                    else ok none
                                  | 4#uscalar =>
                                    if self.circuit.check.passed
                                    then
                                      let i1 ←
                                        keygen.coordinator.signers
                                          self.chosen.commits
                                      let i2 ← keygen.seeds.COMMITS
                                      if i1 >= i2
                                      then
                                        ok (some keygen.coordinator.Ask.Cubes)
                                      else ok none
                                    else ok none
                                  | 5#uscalar =>
                                    let b10 ←
                                      alloc.vec.Vec.is_empty Global
                                        self.circuit.o3
                                    if b10
                                    then ok none
                                    else ok (some keygen.coordinator.Ask.Key)
                                  | 6#uscalar =>
                                    let b10 ←
                                      alloc.vec.Vec.is_empty Global
                                        self.circuit.tee
                                    if b10
                                    then ok none
                                    else ok (some keygen.coordinator.Ask.Final)
                                  | _ => ok none
                              else
                                match level with
                                | 2#uscalar =>
                                  ok (some keygen.coordinator.Ask.Prove)
                                | 3#uscalar =>
                                  let b9 ←
                                    keygen.coordinator.circuit.Coordinator.all_proofs
                                      self
                                  if b9
                                  then
                                    let b10 ←
                                      keygen.coordinator.circuit.Coordinator.waits
                                        self j
                                    if b10
                                    then ok none
                                    else ok (some keygen.coordinator.Ask.Ends)
                                  else ok none
                                | 4#uscalar =>
                                  if self.circuit.check.passed
                                  then
                                    let i1 ←
                                      keygen.coordinator.signers
                                        self.chosen.commits
                                    let i2 ← keygen.seeds.COMMITS
                                    if i1 >= i2
                                    then ok (some keygen.coordinator.Ask.Cubes)
                                    else ok none
                                  else ok none
                                | 5#uscalar =>
                                  let b9 ←
                                    alloc.vec.Vec.is_empty Global
                                      self.circuit.o3
                                  if b9
                                  then ok none
                                  else ok (some keygen.coordinator.Ask.Key)
                                | 6#uscalar =>
                                  let b9 ←
                                    alloc.vec.Vec.is_empty Global
                                      self.circuit.tee
                                  if b9
                                  then ok none
                                  else ok (some keygen.coordinator.Ask.Final)
                                | _ => ok none
                            else
                              match level with
                              | 2#uscalar =>
                                ok (some keygen.coordinator.Ask.Prove)
                              | 3#uscalar =>
                                let b8 ←
                                  keygen.coordinator.circuit.Coordinator.all_proofs
                                    self
                                if b8
                                then
                                  let b9 ←
                                    keygen.coordinator.circuit.Coordinator.waits
                                      self j
                                  if b9
                                  then ok none
                                  else ok (some keygen.coordinator.Ask.Ends)
                                else ok none
                              | 4#uscalar =>
                                if self.circuit.check.passed
                                then
                                  let i1 ←
                                    keygen.coordinator.signers
                                      self.chosen.commits
                                  let i2 ← keygen.seeds.COMMITS
                                  if i1 >= i2
                                  then ok (some keygen.coordinator.Ask.Cubes)
                                  else ok none
                                else ok none
                              | 5#uscalar =>
                                let b8 ←
                                  alloc.vec.Vec.is_empty Global self.circuit.o3
                                if b8
                                then ok none
                                else ok (some keygen.coordinator.Ask.Key)
                              | 6#uscalar =>
                                let b8 ←
                                  alloc.vec.Vec.is_empty Global
                                    self.circuit.tee
                                if b8
                                then ok none
                                else ok (some keygen.coordinator.Ask.Final)
                              | _ => ok none
                          else ok none
                  else ok none
          else ok none
      else
        let i ← keygen.coordinator.signers self.circuit.finals
        if i > keygen.seeds.FAULTS
        then
          let last : Bool ←
            if level = keygen.coordinator.KEYED
            then
              do
              let b2 ← Array.index_usize self.whole j
              if b2
              then ok false
              else
                let o ←
                  keygen.coordinator.circuit.Coordinator.opening_request self j
                    1#usize
                ok (core.option.Option.is_some o)
            else ok false
          let o ← Array.index_usize self.circuit.finals j
          let b2 := core.option.Option.is_some o
          if b2
          then ok none
          else
            if last
            then ok (some keygen.coordinator.Ask.Final)
            else ok (some keygen.coordinator.Ask.Repair)
        else
          if level = keygen.coordinator.NEW
          then
            let b2 ← Array.index_usize self.circuit.stands 0#usize
            if b2
            then ok (some (keygen.coordinator.Ask.List false))
            else
              let v ← Array.index_usize self.circuit.windows 0#usize
              let b3 ← alloc.vec.Vec.is_empty Global v
              ok (some (keygen.coordinator.Ask.List (¬ b3)))
          else
            let b2 ←
              keygen.coordinator.circuit.Coordinator.points_due self 0#usize j
            if b2
            then
              let b3 ← Array.index_usize self.circuit.stands 0#usize
              if b3
              then ok (some (keygen.coordinator.Ask.List false))
              else
                let v ← Array.index_usize self.circuit.windows 0#usize
                let b4 ← alloc.vec.Vec.is_empty Global v
                ok (some (keygen.coordinator.Ask.List (¬ b4)))
            else
              let b3 ← Array.index_usize self.circuit.stands 0#usize
              if b3
              then
                let v ← Array.index_usize self.circuit.windows 1#usize
                let b4 ← alloc.vec.Vec.is_empty Global v
                if b4
                then ok none
                else
                  if level = keygen.coordinator.ACCEPTED
                  then
                    let b5 ← Array.index_usize self.circuit.stands 1#usize
                    ok (some (keygen.coordinator.Ask.Commit (¬ b5)))
                  else
                    let b5 ←
                      keygen.coordinator.circuit.Coordinator.points_due self
                        1#usize j
                    if b5
                    then
                      let b6 ← Array.index_usize self.circuit.stands 1#usize
                      ok (some (keygen.coordinator.Ask.Commit (¬ b6)))
                    else
                      let b6 ← Array.index_usize self.circuit.stands 1#usize
                      if b6
                      then
                        if level >= keygen.coordinator.ENDED
                        then
                          let b7 ← Array.index_usize self.whole j
                          if b7
                          then
                            let b8 ←
                              keygen.coordinator.circuit.Coordinator.waits self
                                j
                            if b8
                            then ok none
                            else
                              match level with
                              | 2#uscalar =>
                                ok (some keygen.coordinator.Ask.Prove)
                              | 3#uscalar =>
                                let b9 ←
                                  keygen.coordinator.circuit.Coordinator.all_proofs
                                    self
                                if b9
                                then
                                  let b10 ←
                                    keygen.coordinator.circuit.Coordinator.waits
                                      self j
                                  if b10
                                  then ok none
                                  else ok (some keygen.coordinator.Ask.Ends)
                                else ok none
                              | 4#uscalar =>
                                if self.circuit.check.passed
                                then
                                  let i1 ←
                                    keygen.coordinator.signers
                                      self.chosen.commits
                                  let i2 ← keygen.seeds.COMMITS
                                  if i1 >= i2
                                  then ok (some keygen.coordinator.Ask.Cubes)
                                  else ok none
                                else ok none
                              | 5#uscalar =>
                                let b9 ←
                                  alloc.vec.Vec.is_empty Global self.circuit.o3
                                if b9
                                then ok none
                                else ok (some keygen.coordinator.Ask.Key)
                              | 6#uscalar =>
                                let b9 ←
                                  alloc.vec.Vec.is_empty Global
                                    self.circuit.tee
                                if b9
                                then ok none
                                else ok (some keygen.coordinator.Ask.Final)
                              | _ => ok none
                          else
                            match level with
                            | 2#uscalar =>
                              ok (some keygen.coordinator.Ask.Prove)
                            | 3#uscalar =>
                              let b8 ←
                                keygen.coordinator.circuit.Coordinator.all_proofs
                                  self
                              if b8
                              then
                                let b9 ←
                                  keygen.coordinator.circuit.Coordinator.waits
                                    self j
                                if b9
                                then ok none
                                else ok (some keygen.coordinator.Ask.Ends)
                              else ok none
                            | 4#uscalar =>
                              if self.circuit.check.passed
                              then
                                let i1 ←
                                  keygen.coordinator.signers
                                    self.chosen.commits
                                let i2 ← keygen.seeds.COMMITS
                                if i1 >= i2
                                then ok (some keygen.coordinator.Ask.Cubes)
                                else ok none
                              else ok none
                            | 5#uscalar =>
                              let b8 ←
                                alloc.vec.Vec.is_empty Global self.circuit.o3
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Key)
                            | 6#uscalar =>
                              let b8 ←
                                alloc.vec.Vec.is_empty Global self.circuit.tee
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Final)
                            | _ => ok none
                        else
                          match level with
                          | 2#uscalar => ok (some keygen.coordinator.Ask.Prove)
                          | 3#uscalar =>
                            let b7 ←
                              keygen.coordinator.circuit.Coordinator.all_proofs
                                self
                            if b7
                            then
                              let b8 ←
                                keygen.coordinator.circuit.Coordinator.waits
                                  self j
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Ends)
                            else ok none
                          | 4#uscalar =>
                            if self.circuit.check.passed
                            then
                              let i1 ←
                                keygen.coordinator.signers self.chosen.commits
                              let i2 ← keygen.seeds.COMMITS
                              if i1 >= i2
                              then ok (some keygen.coordinator.Ask.Cubes)
                              else ok none
                            else ok none
                          | 5#uscalar =>
                            let b7 ←
                              alloc.vec.Vec.is_empty Global self.circuit.o3
                            if b7
                            then ok none
                            else ok (some keygen.coordinator.Ask.Key)
                          | 6#uscalar =>
                            let b7 ←
                              alloc.vec.Vec.is_empty Global self.circuit.tee
                            if b7
                            then ok none
                            else ok (some keygen.coordinator.Ask.Final)
                          | _ => ok none
                      else ok none
              else ok none
    else
      let i ← keygen.coordinator.signers self.circuit.finals
      if i > keygen.seeds.FAULTS
      then
        let last : Bool ←
          if level = keygen.coordinator.KEYED
          then
            do
            let b1 ← Array.index_usize self.whole j
            if b1
            then ok false
            else
              let o ←
                keygen.coordinator.circuit.Coordinator.opening_request self j
                  1#usize
              ok (core.option.Option.is_some o)
          else ok false
        let o ← Array.index_usize self.circuit.finals j
        let b1 := core.option.Option.is_some o
        if b1
        then ok none
        else
          if last
          then ok (some keygen.coordinator.Ask.Final)
          else ok (some keygen.coordinator.Ask.Repair)
      else
        if level = keygen.coordinator.NEW
        then
          let b1 ← Array.index_usize self.circuit.stands 0#usize
          if b1
          then ok (some (keygen.coordinator.Ask.List false))
          else
            let v ← Array.index_usize self.circuit.windows 0#usize
            let b2 ← alloc.vec.Vec.is_empty Global v
            ok (some (keygen.coordinator.Ask.List (¬ b2)))
        else
          let b1 ←
            keygen.coordinator.circuit.Coordinator.points_due self 0#usize j
          if b1
          then
            let b2 ← Array.index_usize self.circuit.stands 0#usize
            if b2
            then ok (some (keygen.coordinator.Ask.List false))
            else
              let v ← Array.index_usize self.circuit.windows 0#usize
              let b3 ← alloc.vec.Vec.is_empty Global v
              ok (some (keygen.coordinator.Ask.List (¬ b3)))
          else
            let b2 ← Array.index_usize self.circuit.stands 0#usize
            if b2
            then
              let v ← Array.index_usize self.circuit.windows 1#usize
              let b3 ← alloc.vec.Vec.is_empty Global v
              if b3
              then ok none
              else
                if level = keygen.coordinator.ACCEPTED
                then
                  let b4 ← Array.index_usize self.circuit.stands 1#usize
                  ok (some (keygen.coordinator.Ask.Commit (¬ b4)))
                else
                  let b4 ←
                    keygen.coordinator.circuit.Coordinator.points_due self
                      1#usize j
                  if b4
                  then
                    let b5 ← Array.index_usize self.circuit.stands 1#usize
                    ok (some (keygen.coordinator.Ask.Commit (¬ b5)))
                  else
                    let b5 ← Array.index_usize self.circuit.stands 1#usize
                    if b5
                    then
                      if level >= keygen.coordinator.ENDED
                      then
                        let b6 ← Array.index_usize self.whole j
                        if b6
                        then
                          let b7 ←
                            keygen.coordinator.circuit.Coordinator.waits self j
                          if b7
                          then ok none
                          else
                            match level with
                            | 2#uscalar =>
                              ok (some keygen.coordinator.Ask.Prove)
                            | 3#uscalar =>
                              let b8 ←
                                keygen.coordinator.circuit.Coordinator.all_proofs
                                  self
                              if b8
                              then
                                let b9 ←
                                  keygen.coordinator.circuit.Coordinator.waits
                                    self j
                                if b9
                                then ok none
                                else ok (some keygen.coordinator.Ask.Ends)
                              else ok none
                            | 4#uscalar =>
                              if self.circuit.check.passed
                              then
                                let i1 ←
                                  keygen.coordinator.signers
                                    self.chosen.commits
                                let i2 ← keygen.seeds.COMMITS
                                if i1 >= i2
                                then ok (some keygen.coordinator.Ask.Cubes)
                                else ok none
                              else ok none
                            | 5#uscalar =>
                              let b8 ←
                                alloc.vec.Vec.is_empty Global self.circuit.o3
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Key)
                            | 6#uscalar =>
                              let b8 ←
                                alloc.vec.Vec.is_empty Global self.circuit.tee
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Final)
                            | _ => ok none
                        else
                          match level with
                          | 2#uscalar => ok (some keygen.coordinator.Ask.Prove)
                          | 3#uscalar =>
                            let b7 ←
                              keygen.coordinator.circuit.Coordinator.all_proofs
                                self
                            if b7
                            then
                              let b8 ←
                                keygen.coordinator.circuit.Coordinator.waits
                                  self j
                              if b8
                              then ok none
                              else ok (some keygen.coordinator.Ask.Ends)
                            else ok none
                          | 4#uscalar =>
                            if self.circuit.check.passed
                            then
                              let i1 ←
                                keygen.coordinator.signers self.chosen.commits
                              let i2 ← keygen.seeds.COMMITS
                              if i1 >= i2
                              then ok (some keygen.coordinator.Ask.Cubes)
                              else ok none
                            else ok none
                          | 5#uscalar =>
                            let b7 ←
                              alloc.vec.Vec.is_empty Global self.circuit.o3
                            if b7
                            then ok none
                            else ok (some keygen.coordinator.Ask.Key)
                          | 6#uscalar =>
                            let b7 ←
                              alloc.vec.Vec.is_empty Global self.circuit.tee
                            if b7
                            then ok none
                            else ok (some keygen.coordinator.Ask.Final)
                          | _ => ok none
                      else
                        match level with
                        | 2#uscalar => ok (some keygen.coordinator.Ask.Prove)
                        | 3#uscalar =>
                          let b6 ←
                            keygen.coordinator.circuit.Coordinator.all_proofs
                              self
                          if b6
                          then
                            let b7 ←
                              keygen.coordinator.circuit.Coordinator.waits self
                                j
                            if b7
                            then ok none
                            else ok (some keygen.coordinator.Ask.Ends)
                          else ok none
                        | 4#uscalar =>
                          if self.circuit.check.passed
                          then
                            let i1 ←
                              keygen.coordinator.signers self.chosen.commits
                            let i2 ← keygen.seeds.COMMITS
                            if i1 >= i2
                            then ok (some keygen.coordinator.Ask.Cubes)
                            else ok none
                          else ok none
                        | 5#uscalar =>
                          let b6 ←
                            alloc.vec.Vec.is_empty Global self.circuit.o3
                          if b6
                          then ok none
                          else ok (some keygen.coordinator.Ask.Key)
                        | 6#uscalar =>
                          let b6 ←
                            alloc.vec.Vec.is_empty Global self.circuit.tee
                          if b6
                          then ok none
                          else ok (some keygen.coordinator.Ask.Final)
                        | _ => ok none
                    else ok none
            else ok none

/-- [nunatak_stateless::keygen::coordinator::SLOTS]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.coordinator.SLOTS : Std.Usize := 16#usize

/-- [nunatak_stateless::keygen::coordinator::slot]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.slot
  (ask : keygen.coordinator.Ask) : Result Std.Usize := do
  match ask with
  | keygen.coordinator.Ask.Marks => ok 0#usize
  | keygen.coordinator.Ask.Hello => ok 1#usize
  | keygen.coordinator.Ask.Deal => ok 2#usize
  | keygen.coordinator.Ask.List _ => ok 3#usize
  | keygen.coordinator.Ask.Forward «to» => 11#usize + «to»
  | keygen.coordinator.Ask.Commit _ => ok 4#usize
  | keygen.coordinator.Ask.Prove => ok 5#usize
  | keygen.coordinator.Ask.Ends => ok 6#usize
  | keygen.coordinator.Ask.Sign => ok 7#usize
  | keygen.coordinator.Ask.Cubes => ok 8#usize
  | keygen.coordinator.Ask.Key => ok 9#usize
  | keygen.coordinator.Ask.Final => ok 10#usize
  | keygen.coordinator.Ask.Tags _ _ => keygen.coordinator.SLOTS - 1#usize
  | keygen.coordinator.Ask.Repair => keygen.coordinator.SLOTS - 1#usize
  | keygen.coordinator.Ask.Pair => keygen.coordinator.SLOTS - 1#usize

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::signature_due]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.signature_due_loop.body
  (self : keygen.coordinator.Coordinator) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (due : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, due))
  | some j =>
    if due
    then ok (cont (iter1, true))
    else
      let a ← Array.index_usize self.circuit.check.waits j
      let b ← Array.index_usize a h
      if b
      then let b1 ← Array.index_usize self.named j
           ok (cont (iter1, ¬ b1))
      else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::signature_due]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.signature_due_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (h : Std.Usize) (due : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, due1) =>
      keygen.coordinator.circuit.Coordinator.signature_due_loop.body self h
      iter1 due1)
    (iter, due)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::signature_due]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.signature_due
  (self : keygen.coordinator.Coordinator) (h : Std.Usize) : Result Bool := do
  let (self1, due) ←
    keygen.coordinator.circuit.Coordinator.signature_due_loop
      { start := 0#usize, «end» := params.PARTIES } self h false
  if due
  then
    let o ← Array.index_usize self1.circuit.check.sigs h
    ok (core.option.Option.is_none o)
  else ok false

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::late]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.late
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) : Result Bool := do
  let o ← keygen.coordinator.Coordinator.next_step self j
  let (self1, step) ←
    match o with
    | none => ok (self, false)
    | some ask =>
      do
      massert (j < 4#usize)
      let i ← keygen.coordinator.slot ask
      let a ← Array.index_usize self.open j
      let step1 ← Array.index_usize a i
      ok (self, step1)
  massert (step || (j < 4#usize))
  if step
  then ok true
  else
    let i ← keygen.coordinator.slot keygen.coordinator.Ask.Sign
    let a ← Array.index_usize self1.open j
    let b ← Array.index_usize a i
    if b
    then keygen.coordinator.circuit.Coordinator.signature_due self1 j
    else ok false

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::held_up]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.held_up
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) : Result Bool := do
  let b ← Array.index_usize self.marks_due j
  if b
  then ok true
  else
    let b1 ← Array.index_usize self.dealt.hello_due j
    if b1
    then ok true
    else
      let o ← Array.index_usize self.dealt.headers j
      ok (core.option.Option.is_none o)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::has_bytes]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.has_bytes
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (cubes : Bool) :
  Result Bool
  := do
  let i ← Array.index_usize self.level j
  if i >= keygen.coordinator.ACCEPTED
  then ok true
  else
    if cubes
    then ok false
    else let b ← Array.index_usize self.chosen.missing j
         ok (¬ b)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::may_enter]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.may_enter
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (cubes : Bool) :
  Result Bool
  := do
  let b ← keygen.coordinator.circuit.Coordinator.has_bytes self j cubes
  if b
  then
    let b1 ← Array.index_usize self.named j
    if b1
    then ok false
    else
      let b2 ← keygen.coordinator.circuit.Coordinator.late self j
      if b2
      then ok false
      else
        let b3 ← keygen.coordinator.circuit.Coordinator.held_up self j
        ok (¬ b3)
  else ok false

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::misses_without]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.misses_without_loop0_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (left_out : Std.Usize) (cubes : Bool)
  (a17 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some b3 =>
    if ok1
    then
      if b3 = left_out
      then ok (cont (iter1, true))
      else
        let ok2 ←
          keygen.coordinator.circuit.Coordinator.paired
            {
              ids := a,
              pi := a1,
              key := v,
              secret := v1,
              coordinators := v2,
              stage := s,
              paused := s1,
              asked := a2,
              sent := a3,
              sent_whole := a4,
              replies := a5,
              shown := v3,
              shown_version := a6,
              marks_due := a7,
              took_over := b,
              marks := a8,
              named := a9,
              «open» := a10,
              whole := a11,
              misses := a12,
              fails := a13,
              level := a14,
              best := a15,
              moved := b1,
              idle := b2,
              lambda := a16,
              dealt := d,
              chosen := c,
              circuit := c1,
              ending := e,
              rounds := i,
              refusals := v4,
              stamps := s2,
              counts := c2
            } a17 b3 cubes
        ok (cont (iter1, ok2))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::misses_without]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.misses_without_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (left_out : Std.Usize) (cubes : Bool)
  (ok1 : Bool) (a17 : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) =>
      keygen.coordinator.circuit.Coordinator.misses_without_loop0_loop0.body a
      a1 v v1 v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1
      b2 a16 d c c1 e i v4 s2 c2 left_out cubes a17 iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::misses_without]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.misses_without_loop0.body
  (self : keygen.coordinator.Coordinator) (left_out : Std.Usize) (cubes : Bool)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    (Bool × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, sum))
  | some a =>
    if a != left_out
    then
      let ok2 : Bool ←
        if ok1
        then keygen.coordinator.circuit.Coordinator.may_enter self a cubes
        else ok false
      let i ← Array.index_usize self.misses a
      let sum1 ← sum + i
      let ok3 ←
        keygen.coordinator.circuit.Coordinator.misses_without_loop0_loop0
          { start := 0#usize, «end» := a } self.ids self.pi self.key
          self.secret self.coordinators self.stage self.paused self.asked
          self.sent self.sent_whole self.replies self.shown self.shown_version
          self.marks_due self.took_over self.marks self.named self.open
          self.whole self.misses self.fails self.level self.best self.moved
          self.idle self.lambda self.dealt self.chosen self.circuit self.ending
          self.rounds self.refusals self.stamps self.counts left_out cubes ok2
          a
      ok (cont (iter1, ok3, sum1))
    else ok (cont (iter1, ok1, sum))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::misses_without]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.misses_without_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (left_out : Std.Usize) (cubes : Bool)
  (ok1 : Bool) (sum : Std.Usize) :
  Result (Bool × Std.Usize)
  := do
  loop
    (fun (iter1, ok2, sum1) =>
      keygen.coordinator.circuit.Coordinator.misses_without_loop0.body self
      left_out cubes iter1 ok2 sum1)
    (iter, ok1, sum)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::misses_without]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.misses_without
  (self : keygen.coordinator.Coordinator) (left_out : Std.Usize) (cubes : Bool)
  :
  Result (Option Std.Usize)
  := do
  let (ok1, sum) ←
    keygen.coordinator.circuit.Coordinator.misses_without_loop0
      { start := 0#usize, «end» := params.PARTIES } self left_out cubes true
      0#usize
  if ok1
  then ok (some sum)
  else ok none

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::choose]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.choose_loop.body
  (self : keygen.coordinator.Coordinator) (cubes : Bool)
  (iter : core.ops.range.Range Std.Usize) (best : Option Std.Usize)
  (least : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize) ×
    Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some x =>
    let o1 ← keygen.coordinator.circuit.Coordinator.misses_without self x cubes
    match o1 with
    | none => ok (cont (iter1, best, least))
    | some sum =>
      if sum <= least
      then ok (cont (iter1, o, sum))
      else ok (cont (iter1, best, least))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::choose]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.choose_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (cubes : Bool)
  (best : Option Std.Usize) (least : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, best1, least1) =>
      keygen.coordinator.circuit.Coordinator.choose_loop.body self cubes iter1
      best1 least1)
    (iter, best, least)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::choose]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.choose
  (self : keygen.coordinator.Coordinator) (cubes : Bool) :
  Result (Option (Array Bool 4#usize))
  := do
  let parties := Array.repeat 4#usize true
  let o ←
    keygen.coordinator.circuit.Coordinator.misses_without self params.PARTIES
      cubes
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      o (some 0#usize)
  if b
  then ok (some parties)
  else
    let best ←
      keygen.coordinator.circuit.Coordinator.choose_loop
        { start := 0#usize, «end» := params.PARTIES } self cubes none
        core.num.Usize.MAX
    match best with
    | none => ok none
    | some x => let parties1 ← Array.update parties x false
                ok (some parties1)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::stuck]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.stuck
  (self : keygen.coordinator.Coordinator) (round : Std.Usize) (m : Std.Usize)
  (idle : Bool) :
  Result Bool
  := do
  let i ← Array.index_usize self.level m
  let i1 ← Array.index_usize self.best m
  let (c, out) ←
    if i < i1
    then ok (self.chosen, true)
    else
      do
      let i2 ← Array.index_usize self.level m
      if i2 = keygen.coordinator.NEW
      then
        let behind ← Array.index_usize self.chosen.missing m
        ok (self.chosen, behind)
      else ok (self.chosen, false)
  let b ← Array.index_usize self.named m
  let out1 : Bool ←
    if b
    then ok true
    else
      do
      let b1 ←
        keygen.coordinator.circuit.Coordinator.late { self with chosen := c } m
      if b1
      then ok true
      else
        let b2 ←
          keygen.coordinator.circuit.Coordinator.held_up
            { self with chosen := c } m
        if b2
        then ok true
        else ok out
  if out1
  then
    let v ← Array.index_usize self.circuit.windows round
    let s := alloc.vec.Vec.deref v
    let b1 ← keygen.coordinator.member s m
    if b1
    then
      let b2 ←
        keygen.coordinator.circuit.Coordinator.points_due
          { self with chosen := c } round m
      let points : Bool ←
        if b2
        then
          if round = 0#usize
          then ok true
          else Array.index_usize self.circuit.stands 0#usize
        else ok false
      let o ← Array.index_usize self.circuit.check.proofs m
      let b3 := core.option.Option.is_none o
      let proof : Bool ←
        if b3
        then
          do
          let b4 ← Array.index_usize self.named m
          if b4
          then ok true
          else
            let b5 ← Array.index_usize self.circuit.stands 0#usize
            if b5
            then Array.index_usize self.circuit.stands 1#usize
            else ok false
        else ok false
      if points
      then ok true
      else
        if proof
        then ok true
        else
          if idle
          then
            keygen.coordinator.circuit.Coordinator.signature_due
              { self with chosen := c } m
          else ok false
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::coordinator::cut]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.cut_loop0.body
  (parties : Array Bool 4#usize) (iter : core.ops.range.Range Std.Usize)
  (active : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done active)
  | some j =>
    let b ← Array.index_usize parties j
    if b
    then let active1 ← alloc.vec.Vec.push active j
         ok (cont (iter1, active1))
    else ok (cont (iter1, active))

/-- [nunatak_stateless::keygen::coordinator::cut]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.cut_loop0
  (iter : core.ops.range.Range Std.Usize) (parties : Array Bool 4#usize)
  (active : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, active1) => keygen.coordinator.cut_loop0.body parties iter1
      active1)
    (iter, active)

/-- [nunatak_stateless::keygen::coordinator::cut]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.cut_loop1.body
  (segment : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec engine.Window) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.Window)) (alloc.vec.Vec engine.Window))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let (w1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.Window) w k
    let w2 := index_mut_back { w1 with segment }
    ok (cont (iter1, w2))

/-- [nunatak_stateless::keygen::coordinator::cut]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.cut_loop1
  (iter : core.ops.range.Range Std.Usize) (segment : Std.Usize)
  (w : alloc.vec.Vec engine.Window) :
  Result (alloc.vec.Vec engine.Window)
  := do
  loop
    (fun (iter1, w1) => keygen.coordinator.cut_loop1.body segment iter1 w1)
    (iter, w)

/-- [nunatak_stateless::keygen::coordinator::cut]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.cut
  (parties : Array Bool 4#usize) (segment : Std.Usize) :
  Result (alloc.vec.Vec engine.Window)
  := do
  let active ←
    keygen.coordinator.cut_loop0 { start := 0#usize, «end» := params.PARTIES }
      parties (alloc.vec.Vec.new Std.Usize)
  let s := alloc.vec.Vec.deref active
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ keygen.key.VALUES ]))
  let w ← engine.windows_for s s1
  let i := alloc.vec.Vec.len w
  keygen.coordinator.cut_loop1 { start := 0#usize, «end» := i } segment w

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::close_requests]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.close_requests_loop.body
  (parties : Array Bool 4#usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let b ← Array.index_usize parties j
    if b
    then
      let a := Array.repeat 16#usize false
      let a1 ← Array.update self.open j a
      ok (cont (iter1, { self with «open» := a1 }))
    else ok (cont (iter1, self))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::close_requests]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.close_requests_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (parties : Array Bool 4#usize) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.circuit.Coordinator.close_requests_loop.body parties
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::close_requests]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.close_requests
  (self : keygen.coordinator.Coordinator) (parties : Array Bool 4#usize) :
  Result keygen.coordinator.Coordinator
  := do
  keygen.coordinator.circuit.Coordinator.close_requests_loop
    { start := 0#usize, «end» := params.PARTIES } self parties

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::cut_anew]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.cut_anew_loop.body
  (a : Array (alloc.vec.Vec engine.Window) 2#usize)
  (parties : Array Bool 4#usize) (iter : core.ops.range.Range Std.Usize)
  (outside : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some j =>
    if outside
    then ok (cont (iter1, true))
    else
      let b ← Array.index_usize parties j
      if b
      then ok (cont (iter1, false))
      else
        let v ← Array.index_usize a 1#usize
        let s := alloc.vec.Vec.deref v
        let outside1 ← keygen.coordinator.member s j
        ok (cont (iter1, outside1))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::cut_anew]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.cut_anew_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec engine.Window) 2#usize)
  (parties : Array Bool 4#usize) (outside : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, outside1) =>
      keygen.coordinator.circuit.Coordinator.cut_anew_loop.body a parties iter1
      outside1)
    (iter, outside)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::cut_anew]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.cut_anew
  (self : keygen.coordinator.Coordinator) (parties : Array Bool 4#usize) :
  Result keygen.coordinator.Coordinator
  := do
  let outside ←
    keygen.coordinator.circuit.Coordinator.cut_anew_loop
      { start := 0#usize, «end» := params.PARTIES } self.circuit.windows
      parties self.circuit.trusted
  let self1 ← keygen.coordinator.circuit.Coordinator.drop_round self 0#usize
  let self2 ←
    if outside
    then keygen.coordinator.circuit.Coordinator.drop_round self1 1#usize
    else ok self1
  let v ← keygen.coordinator.cut parties 0#usize
  massert (0#usize < 2#usize)
  let (v1, index_mut_back) ←
    Array.index_mut_usize self2.circuit.windows 0#usize
  let a := index_mut_back v1
  let a1 ← Array.update a 0#usize v
  let self3 ←
    keygen.coordinator.circuit.Coordinator.close_requests
      { self2 with circuit := { self2.circuit with windows := a1 } } parties
  if self.circuit.trusted
  then
    let v2 ← keygen.coordinator.cut parties 1#usize
    massert (1#usize < 2#usize)
    let (v3, index_mut_back1) ←
      Array.index_mut_usize self3.circuit.windows 1#usize
    let a2 := index_mut_back1 v3
    let a3 ← Array.update a2 1#usize v2
    let a4 := Array.repeat 2#usize true
    ok
      {
        self3
          with
          circuit :=
            { self3.circuit with windows := a3, stands := a4, bare := true }
      }
  else ok self3

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::mend_windows]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.mend_windows_loop.body
  (self : keygen.coordinator.Coordinator) (idle : Bool)
  (iter : core.ops.range.Range Std.Usize) (bad : Array Bool 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 2#usize))
    (Array Bool 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some m =>
    let b ← Array.index_usize bad 0#usize
    let b1 : Bool ←
      if b
      then ok true
      else keygen.coordinator.circuit.Coordinator.stuck self 0#usize m idle
    let bad1 ← Array.update bad 0#usize b1
    let b2 ← Array.index_usize bad1 1#usize
    let b3 : Bool ←
      if b2
      then ok true
      else keygen.coordinator.circuit.Coordinator.stuck self 1#usize m idle
    let a ← Array.update bad1 1#usize b3
    ok (cont (iter1, a))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::mend_windows]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.mend_windows_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (idle : Bool)
  (bad : Array Bool 2#usize) :
  Result (Array Bool 2#usize)
  := do
  loop
    (fun (iter1, bad1) =>
      keygen.coordinator.circuit.Coordinator.mend_windows_loop.body self idle
      iter1 bad1)
    (iter, bad)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::mend_windows]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.mend_windows
  (self : keygen.coordinator.Coordinator) (idle : Bool) :
  Result keygen.coordinator.Coordinator
  := do
  let bad := Array.repeat 2#usize false
  let bad1 ←
    keygen.coordinator.circuit.Coordinator.mend_windows_loop
      { start := 0#usize, «end» := params.PARTIES } self idle bad
  let b ← Array.index_usize bad1 0#usize
  let (self1, whole) ←
    if b
    then ok (self, true)
    else
      do
      let v ← Array.index_usize self.circuit.windows 0#usize
      let b1 ← alloc.vec.Vec.is_empty Global v
      let b2 : Bool ←
        if b1
        then ok true
        else
          do
          let b3 ← Array.index_usize bad1 1#usize
          if b3
          then ok self.circuit.trusted
          else ok false
      ok (self, b2)
  let b1 ← Array.index_usize self1.circuit.stands 0#usize
  let cubes : Bool ←
    if b1
    then
      do
      let b2 ← Array.index_usize bad1 1#usize
      if b2
      then ok true
      else
        let v ← Array.index_usize self1.circuit.windows 1#usize
        alloc.vec.Vec.is_empty Global v
    else ok false
  if whole
  then
    let o ← keygen.coordinator.circuit.Coordinator.choose self1 false
    match o with
    | none => ok self1
    | some parties =>
      let self2 ← keygen.coordinator.circuit.Coordinator.cut_anew self1 parties
      let b2 ← Array.index_usize bad1 0#usize
      let b3 ← if b2
               then ok true
               else Array.index_usize bad1 1#usize
      let i ← lift (UScalar.cast_fromBool .Usize b3)
      let i1 ← self2.counts.repeats + i
      ok { self2 with counts := { self2.counts with repeats := i1 } }
  else
    if cubes
    then
      let o ← keygen.coordinator.circuit.Coordinator.choose self1 true
      match o with
      | none =>
        let o1 ← keygen.coordinator.circuit.Coordinator.choose self1 false
        match o1 with
        | none => ok self1
        | some parties =>
          let self2 ←
            keygen.coordinator.circuit.Coordinator.cut_anew self1 parties
          let b2 ← Array.index_usize bad1 0#usize
          let b3 ← if b2
                   then ok true
                   else Array.index_usize bad1 1#usize
          let i ← lift (UScalar.cast_fromBool .Usize b3)
          let i1 ← self2.counts.repeats + i
          ok { self2 with counts := { self2.counts with repeats := i1 } }
      | some parties =>
        let self2 ←
          keygen.coordinator.circuit.Coordinator.drop_round self1 1#usize
        let v ← keygen.coordinator.cut parties 1#usize
        massert (1#usize < 2#usize)
        let (v1, index_mut_back) ←
          Array.index_mut_usize self2.circuit.windows 1#usize
        let a := index_mut_back v1
        let a1 ← Array.update a 1#usize v
        let self3 ←
          keygen.coordinator.circuit.Coordinator.close_requests
            { self2 with circuit := { self2.circuit with windows := a1 } }
            parties
        let b2 ← Array.index_usize bad1 1#usize
        let i ← lift (UScalar.cast_fromBool .Usize b2)
        let i1 ← self3.counts.repeats + i
        ok { self3 with counts := { self3.counts with repeats := i1 } }
    else ok self1

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::reach]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.reach
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (level : Std.U8) :
  Result keygen.coordinator.Coordinator
  := do
  let i ← Array.index_usize self.level j
  if i < level
  then
    let (_, index_mut_back) ← Array.index_mut_usize self.level j
    let i1 ← Array.index_usize self.best j
    if i1 < level
    then
      let a ← Array.update self.best j level
      let a1 := index_mut_back level
      ok { self with level := a1, best := a, moved := true }
    else let a := index_mut_back level
         ok { self with level := a }
  else
    let i1 ← Array.index_usize self.best j
    if i1 < level
    then
      let a ← Array.update self.best j level
      ok { self with best := a, moved := true }
    else ok self

/-- [nunatak_stateless::keygen::coordinator::shaped]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.shaped_loop.body
  (windows : Slice engine.Window) (j : Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (seen : Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Bool)
    (Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seen, ok1))
  | some k =>
    let w ← Slice.index_usize windows k
    let b ← engine.Window.has w j
    if b
    then
      let (iter2, ok2) ←
        if ok1
        then
          do
          let i := Slice.len points
          let b1 : Bool ←
            if seen < i
            then
              do
              let v ← Slice.index_usize points seen
              let i1 := alloc.vec.Vec.len v
              let w1 ← Slice.index_usize windows k
              let w2 ← Slice.index_usize windows k
              let i2 ← w1.hi - w2.lo
              ok (i1 = i2)
            else ok false
          ok (iter1, b1)
        else ok (iter1, false)
      let seen1 ← seen + 1#usize
      ok (cont (iter2, seen1, ok2))
    else ok (cont (iter1, seen, ok1))

/-- [nunatak_stateless::keygen::coordinator::shaped]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.shaped_loop
  (iter : core.ops.range.Range Std.Usize) (windows : Slice engine.Window)
  (j : Std.Usize) (points : Slice (alloc.vec.Vec Std.U32)) (seen : Std.Usize)
  (ok1 : Bool) :
  Result (Std.Usize × Bool)
  := do
  loop
    (fun (iter1, seen1, ok2) => keygen.coordinator.shaped_loop.body windows j
      points iter1 seen1 ok2)
    (iter, seen, ok1)

/-- [nunatak_stateless::keygen::coordinator::shaped]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.shaped
  (windows : Slice engine.Window) (j : Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U32)) :
  Result Bool
  := do
  let i := Slice.len windows
  let (seen, ok1) ←
    keygen.coordinator.shaped_loop { start := 0#usize, «end» := i } windows j
      points 0#usize true
  if ok1
  then let i1 := Slice.len points
       ok (seen = i1)
  else ok false

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_commit]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_commit
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) («with» : Bool)
  (sig : Option (alloc.vec.Vec Std.U8))
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let (self1, valid) ←
    match sig with
    | none => ok (self, true)
    | some s =>
      do
      let s1 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
            ]))
      let s2 ← lift (Array.to_slice self.lambda)
      let s3 := alloc.vec.Vec.deref s
      let valid1 ← keygen.seeds.signed self.ids self.pi j s1 s2 s3
      ok (self, valid1)
  if valid
  then
    let v ←
      keygen.coordinator.circuit.Coordinator.windows_sent self1 1#usize «with»
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref points
    let b ← keygen.coordinator.shaped s j s1
    if b
    then
      let b1 := core.option.Option.is_some sig
      let self2 ←
        do
        massert ((¬ b1) || (j < 4#usize))
        if b1
        then
          let (o, index_mut_back) ←
            Array.index_mut_usize self1.chosen.commits j
          let a := index_mut_back o
          let a1 ← Array.update a j sig
          ok { self1 with chosen := { self1.chosen with commits := a1 } }
        else ok self1
      let self3 ←
        keygen.coordinator.circuit.Coordinator.keep_points self2 1#usize j
          «with» points
      let self4 ←
        keygen.coordinator.Coordinator.reach self3 j
          keygen.coordinator.COMMITTED
      ok (true, self4)
    else ok (false, self1)
  else ok (false, self1)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::view_after]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.view_after_loop.body
  (c : keygen.coordinator.Circuit) (iter : core.ops.range.Range Std.Usize)
  (v : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    match k.val with
    | 0 =>
      let v1 ← Array.index_usize c.opened 0#usize
      let s := alloc.vec.Vec.deref v1
      let v2 ← keygen.key.next_view v s
      ok (cont (iter1, v2))
    | 1 =>
      let v1 ← Array.index_usize c.opened 1#usize
      let s := alloc.vec.Vec.deref v1
      let v2 ← keygen.key.next_view v s
      ok (cont (iter1, v2))
    | 2 =>
      let s := alloc.vec.Vec.deref c.o3
      let v1 ← keygen.key.next_view v s
      ok (cont (iter1, v1))
    | _ =>
      let s := alloc.vec.Vec.deref c.tee
      let v1 ← keygen.key.next_view v s
      ok (cont (iter1, v1))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::view_after]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.view_after_loop
  (iter : core.ops.range.Range Std.Usize) (c : keygen.coordinator.Circuit)
  (v : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, v1) =>
      keygen.coordinator.circuit.Coordinator.view_after_loop.body c iter1 v1)
    (iter, v)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::view_after]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.view_after
  (self : keygen.coordinator.Coordinator) (count : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← keygen.seeds.first_digest self.pi self.lambda
  let v ← keygen.key.first_view a 0#u32
  keygen.coordinator.circuit.Coordinator.view_after_loop
    { start := 0#usize, «end» := count } self.circuit v

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::check_context]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.check_context
  (self : keygen.coordinator.Coordinator) :
  Result ((Array Std.U8 64#usize) × extension.Fq16)
  := do
  let a ← keygen.coordinator.circuit.Coordinator.view_after self 2#usize
  let v ← keygen.coordinator.circuit.Coordinator.all_windows self
  let s := alloc.vec.Vec.deref v
  engine.gamma a s

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::sent_by]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.sent_by_loop0_loop0.body
  (a : Array (alloc.vec.Vec engine.Window) 2#usize)
  (a1 : Array (Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  2#usize) (h : Std.Usize) (round : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (seen : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a2 ← Array.index_usize a1 round
    let o1 ← Array.index_usize a2 h
    match o1 with
    | none =>
      let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U32)
      ok (cont (iter1, out1, seen))
    | some p =>
      let v ← Array.index_usize a round
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.Window) v k
      let b ← engine.Window.has w h
      if b
      then
        let i := alloc.vec.Vec.len p
        if seen < i
        then
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U32)) p seen
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v1
          let out1 ← alloc.vec.Vec.push out v2
          let seen1 ← seen + 1#usize
          ok (cont (iter1, out1, seen1))
        else
          let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U32)
          ok (cont (iter1, out1, seen))
      else
        let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U32)
        ok (cont (iter1, out1, seen))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::sent_by]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.sent_by_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec engine.Window) 2#usize)
  (a1 : Array (Array (Option (alloc.vec.Vec (alloc.vec.Vec Std.U32))) 4#usize)
  2#usize) (h : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (round : Std.Usize) (seen : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1, seen1) =>
      keygen.coordinator.circuit.Coordinator.sent_by_loop0_loop0.body a a1 h
      round iter1 out1 seen1)
    (iter, out, seen)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::sent_by]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.sent_by_loop0.body
  (self : keygen.coordinator.Coordinator) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some round =>
    let v ← Array.index_usize self.circuit.windows round
    let i := alloc.vec.Vec.len v
    let out1 ←
      keygen.coordinator.circuit.Coordinator.sent_by_loop0_loop0
        { start := 0#usize, «end» := i } self.circuit.windows
        self.circuit.points h out round 0#usize
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::sent_by]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.sent_by_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (h : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.circuit.Coordinator.sent_by_loop0.body self h iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::sent_by]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.sent_by
  (self : keygen.coordinator.Coordinator) (h : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  keygen.coordinator.circuit.Coordinator.sent_by_loop0
    { start := 0#usize, «end» := 2#usize } self h (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U32))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::provers]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.provers_loop.body
  (self : keygen.coordinator.Coordinator)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let b ← keygen.coordinator.circuit.Coordinator.prover self h
    if b
    then let out1 ← alloc.vec.Vec.push out h
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::provers]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.provers_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.circuit.Coordinator.provers_loop.body self iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::provers]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.provers
  (self : keygen.coordinator.Coordinator) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  keygen.coordinator.circuit.Coordinator.provers_loop
    { start := 0#usize, «end» := params.PARTIES } self (alloc.vec.Vec.new
    Std.Usize)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::name]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.name
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let b : Bool ←
    if self.moved
    then ok true
    else do
         let b1 ← Array.index_usize self.named j
         ok (¬ b1)
  let a ← Array.update self.named j true
  ok { self with named := a, moved := b }

/-- [nunatak_stateless::keygen::coordinator::PROVED]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.PROVED : Std.U8 := 3#u8

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_proof]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_proof
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (proof : engine.Proof) (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let b ← keygen.coordinator.circuit.Coordinator.prover self j
  if b
  then
    let windows ← keygen.coordinator.circuit.Coordinator.all_windows self
    let o ← Array.index_usize self.circuit.check.proofs j
    let other : Bool ←
      match o with
      | none => ok false
      | some p =>
        let (old, _) := p
        core.cmp.PartialEq.ne.trait_default
          engine.Proof.Insts.CoreCmpPartialEqProof old proof
    if other
    then ok (false, self)
    else
      let i := alloc.vec.Vec.len proof.rounds
      let s := alloc.vec.Vec.deref windows
      let i1 ← engine.levels s j
      let i2 ← 2#usize * i1
      let i3 ← i2 + 2#usize
      if i != i3
      then ok (false, self)
      else
        let (_, gamma) ←
          keygen.coordinator.circuit.Coordinator.check_context self
        massert ((¬ self.circuit.bare) || (j < 4#usize))
        if self.circuit.bare
        then
          let (o1, index_mut_back) ←
            Array.index_mut_usize self.circuit.check.proofs j
          let a := index_mut_back o1
          let a1 ← Array.update a j (some (proof, tags1))
          let self1 ←
            keygen.coordinator.Coordinator.reach
              {
                self
                  with
                  circuit :=
                    {
                      self.circuit
                        with
                        check := { self.circuit.check with proofs := a1 }
                    }
              } j keygen.coordinator.PROVED
          ok (true, self1)
        else
          let s1 := alloc.vec.Vec.deref windows
          let v ← keygen.coordinator.circuit.Coordinator.sent_by self j
          let s2 := alloc.vec.Vec.deref v
          let f ← engine.nu_of j gamma s1 s2
          let b1 ←
            core.cmp.PartialEq.ne.trait_default
              extension.Fq16.Insts.CoreCmpPartialEqFq16 f proof.nu
          massert (b1 || (j < 4#usize))
          if b1
          then
            let self1 ← keygen.coordinator.Coordinator.name self j
            ok (true, self1)
          else
            let (o1, index_mut_back) ←
              Array.index_mut_usize self.circuit.check.proofs j
            let a := index_mut_back o1
            let a1 ← Array.update a j (some (proof, tags1))
            let self1 ←
              keygen.coordinator.Coordinator.reach
                {
                  self
                    with
                    circuit :=
                      {
                        self.circuit
                          with
                          check := { self.circuit.check with proofs := a1 }
                      }
                } j keygen.coordinator.PROVED
            ok (true, self1)
  else
    let self1 ←
      keygen.coordinator.Coordinator.reach self j keygen.coordinator.PROVED
    ok (true, self1)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::ends_request]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.ends_request_loop.body
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (proofs : alloc.vec.Vec (Std.Usize × engine.Proof × (Array Std.U8 32#usize) ×
  (Option (alloc.vec.Vec Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
    (alloc.vec.Vec Std.U8))))) (alloc.vec.Vec (Std.Usize × engine.Proof ×
    (Array Std.U8 32#usize) × (Option (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done proofs)
  | some h =>
    let o1 ← Array.index_usize self.circuit.check.proofs h
    match o1 with
    | none => ok (cont (iter1, proofs))
    | some p =>
      let (p1, t) := p
      let p2 ← engine.Proof.Insts.CoreCloneClone.clone p1
      let a ← Array.index_usize t j
      let o2 ← Array.index_usize self.circuit.check.sigs h
      let o3 ←
        core.option.Option.Insts.CoreCloneClone.clone
          (core.clone.CloneallocvecVec core.clone.CloneU8) o2
      let proofs1 ← alloc.vec.Vec.push proofs (h, p2, a, o3)
      ok (cont (iter1, proofs1))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::ends_request]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.ends_request_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (proofs : alloc.vec.Vec (Std.Usize × engine.Proof × (Array Std.U8 32#usize) ×
  (Option (alloc.vec.Vec Std.U8)))) :
  Result (alloc.vec.Vec (Std.Usize × engine.Proof × (Array Std.U8 32#usize) ×
    (Option (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, proofs1) =>
      keygen.coordinator.circuit.Coordinator.ends_request_loop.body self j
      iter1 proofs1)
    (iter, proofs)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::ends_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.ends_request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result keygen.wire.Request
  := do
  let proofs ←
    keygen.coordinator.circuit.Coordinator.ends_request_loop
      { start := 0#usize, «end» := params.PARTIES } self j (alloc.vec.Vec.new
      (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
      (alloc.vec.Vec Std.U8))))
  ok (keygen.wire.Request.Ends proofs)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::given_again]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.given_again
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (step : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let (c, b) ←
    if self.moved
    then ok (self.circuit, true)
    else
      do
      let a ← Array.index_usize self.circuit.check.again j
      let b1 ← Array.index_usize a step
      ok (self.circuit, b1)
  let (a, index_mut_back) ← Array.index_mut_usize c.check.again j
  let a1 ← Array.update a step false
  let a2 := index_mut_back a1
  ok
    {
      self
        with
        moved := b, circuit := { c with check := { c.check with again := a2 } }
    }

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_ends]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_ends
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ends : alloc.vec.Vec Std.U32)
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len ends
  let v ← keygen.coordinator.circuit.Coordinator.provers self
  let i1 := alloc.vec.Vec.len v
  let i2 ← engine.END_VALUES
  let i3 ← i2 * i1
  massert ((i != i3) || (j < 4#usize))
  if i != i3
  then ok (false, self)
  else
    let (o, index_mut_back) ← Array.index_mut_usize self.circuit.check.ends j
    let a := index_mut_back o
    let a1 ← Array.update a j (some (ends, tags1))
    let self1 ←
      keygen.coordinator.circuit.Coordinator.given_again
        {
          self
            with
            circuit :=
              {
                self.circuit
                  with
                  check := { self.circuit.check with ends := a1 }
              }
        } j 0#usize
    let self2 ←
      keygen.coordinator.Coordinator.reach self1 j keygen.coordinator.ENDED
    ok (true, self2)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complain]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_complain_loop0.body
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (provers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ok1))
  | some k =>
    let h ← Slice.index_usize provers k
    if ok1
    then
      if h != j
      then
        let b ← keygen.coordinator.circuit.Coordinator.prover self h
        if b
        then
          let o1 ← Array.index_usize self.circuit.check.sigs h
          let ok2 := core.option.Option.is_none o1
          ok (cont (iter1, ok2))
        else ok (cont (iter1, false))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complain]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_complain_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (provers : Slice Std.Usize) (ok1 : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, ok2) =>
      keygen.coordinator.circuit.Coordinator.take_complain_loop0.body self j
      provers iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complain]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_complain_loop1.body
  (j : Std.Usize) (provers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← Slice.index_usize provers k
    let (a, index_mut_back) ← Array.index_mut_usize self.circuit.check.waits j
    let a1 ← Array.update a i true
    let a2 := index_mut_back a1
    ok (cont (iter1,
      {
        self
          with
          circuit :=
            {
              self.circuit
                with
                check := { self.circuit.check with waits := a2 }
            }
      }))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complain]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_complain_loop1
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (provers : Slice Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.circuit.Coordinator.take_complain_loop1.body j provers
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complain]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_complain
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (provers : Slice Std.Usize) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let b ← core.slice.Slice.is_empty provers
  let i := Slice.len provers
  let (self1, ok1) ←
    keygen.coordinator.circuit.Coordinator.take_complain_loop0
      { start := 0#usize, «end» := i } self j provers (¬ b)
  if ok1
  then
    let i1 := Slice.len provers
    let self2 ←
      keygen.coordinator.circuit.Coordinator.take_complain_loop1
        { start := 0#usize, «end» := i1 } self1 j provers
    ok (true, { self2 with moved := true })
  else ok (false, self1)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_signature]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_signature
  (self : keygen.coordinator.Coordinator) (h : Std.Usize)
  (sig : alloc.vec.Vec Std.U8) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let o ← Array.index_usize self.circuit.check.proofs h
  match o with
  | none => ok (false, self)
  | some p =>
    let (p1, _) := p
    let bytes1 ← engine.Proof.put p1 (alloc.vec.Vec.new Std.U8)
    let (ctx, _) ← keygen.coordinator.circuit.Coordinator.check_context self
    let c ← bytes.Code.new
    let s ← lift (Array.to_slice ctx)
    let c1 ← bytes.Code.fixed c s
    let s1 := alloc.vec.Vec.deref bytes1
    let c2 ← bytes.Code.string c1 s1
    let s2 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8 ]))
    let s3 := alloc.vec.Vec.deref c2.bytes
    let s4 := alloc.vec.Vec.deref sig
    let b ← keygen.seeds.signed self.ids self.pi h s2 s3 s4
    massert ((¬ b) || (h < 4#usize))
    if b
    then
      let (o1, index_mut_back) ←
        Array.index_mut_usize self.circuit.check.sigs h
      let a := index_mut_back o1
      let a1 ← Array.update a h (some sig)
      ok (true,
        {
          self
            with
            moved := true,
            circuit :=
              {
                self.circuit
                  with
                  check := { self.circuit.check with sigs := a1 }
              }
        })
    else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::name_off_line]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.name_off_line_loop.body
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  (met : Array Bool 4#usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let o1 ← Array.index_usize vectors j
    let b := core.option.Option.is_some o1
    if b
    then
      let b1 ← Array.index_usize met j
      if b1
      then ok (cont (iter1, self))
      else
        let self1 ← keygen.coordinator.Coordinator.name self j
        ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::name_off_line]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.name_off_line_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator)
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  (met : Array Bool 4#usize) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.circuit.Coordinator.name_off_line_loop.body vectors
      met iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::name_off_line]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.name_off_line
  (self : keygen.coordinator.Coordinator)
  (vectors : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) :
  Result ((Option ((Array Std.Usize 2#usize) × (Array Bool 4#usize))) ×
    keygen.coordinator.Coordinator)
  := do
  let found ← engine.fit vectors
  match found with
  | none => ok (none, self)
  | some p =>
    let (_, met) := p
    let self1 ←
      keygen.coordinator.circuit.Coordinator.name_off_line_loop
        { start := 0#usize, «end» := params.PARTIES } self vectors met
    ok (found, self1)

/-- [nunatak_stateless::keygen::coordinator::values_of]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.values_of_loop.body
  (v : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8 32#usize)
  4#usize))) 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U32)) 4#usize)) (Array (Option (alloc.vec.Vec Std.U32))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← Array.index_usize v j
    match o1 with
    | none => ok (cont (iter1, out))
    | some p =>
      let (values, _) := p
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 values
      massert (j < 4#usize)
      let (o2, index_mut_back) ← Array.index_mut_usize out j
      let out1 := index_mut_back o2
      let a ← Array.update out1 j (some v1)
      ok (cont (iter1, a))

/-- [nunatak_stateless::keygen::coordinator::values_of]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.values_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8 32#usize)
  4#usize))) 4#usize) (out : Array (Option (alloc.vec.Vec Std.U32)) 4#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.coordinator.values_of_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::values_of]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.values_of
  (v : Array (Option ((alloc.vec.Vec Std.U32) × (Array (Array Std.U8 32#usize)
  4#usize))) 4#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U32)) 4#usize)
  := do
  keygen.coordinator.values_of_loop
    { start := 0#usize, «end» := params.PARTIES } v
    (Array.make 4#usize [ none, none, none, none ])

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_check]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.weigh_check_loop.body
  (bad : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) bad
        k
    let self1 ← keygen.coordinator.Coordinator.name self i
    ok (cont (iter1, self1))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_check]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.weigh_check_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (bad : alloc.vec.Vec Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.circuit.Coordinator.weigh_check_loop.body bad iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_check]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.weigh_check
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let vectors ← keygen.coordinator.values_of self.circuit.check.ends
  let (o, self1) ←
    keygen.coordinator.circuit.Coordinator.name_off_line self vectors
  let b := core.option.Option.is_none o
  if b
  then ok self1
  else
    if self1.circuit.check.passed
    then ok self1
    else
      let v ← keygen.coordinator.circuit.Coordinator.provers self1
      let s := alloc.vec.Vec.deref v
      let o1 ← engine.failed s vectors
      match o1 with
      | none => ok self1
      | some bad =>
        let b1 ← alloc.vec.Vec.is_empty Global bad
        if b1
        then
          ok
            {
              self1
                with
                circuit :=
                  {
                    self1.circuit
                      with
                      trusted := true,
                      check := { self1.circuit.check with passed := true }
                  }
            }
        else
          let i := alloc.vec.Vec.len bad
          let self2 ←
            keygen.coordinator.circuit.Coordinator.weigh_check_loop
              { start := 0#usize, «end» := i } self1 bad
          let c ← keygen.coordinator.Check.Insts.CoreDefaultDefault.default
          keygen.coordinator.Coordinator.cap_levels
            { self2 with circuit := { self2.circuit with check := c } }
            keygen.coordinator.COMMITTED

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::cubes_request]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.cubes_request_loop.body
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (ends : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))))
    (keygen.coordinator.Coordinator × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ends))
  | some i =>
    let o1 ← Array.index_usize self.circuit.check.ends i
    match o1 with
    | none => ok (cont (iter1, ends))
    | some p =>
      let (e, t) := p
      if i != j
      then
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 e
        let a ← Array.index_usize t j
        let ends1 ← alloc.vec.Vec.push ends (i, v, a)
        ok (cont (iter1, ends1))
      else ok (cont (iter1, ends))

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::cubes_request]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.cubes_request_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ends : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) :
  Result (keygen.coordinator.Coordinator × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, ends1) =>
      keygen.coordinator.circuit.Coordinator.cubes_request_loop.body self j
      iter1 ends1)
    (iter, ends)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::cubes_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.cubes_request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result keygen.wire.Request
  := do
  let (self1, ends) ←
    keygen.coordinator.circuit.Coordinator.cubes_request_loop
      { start := 0#usize, «end» := params.PARTIES } self j (alloc.vec.Vec.new
      (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))
  let i ← keygen.seeds.COMMITS
  let v ← keygen.coordinator.first_signatures self1.chosen.commits i
  ok (keygen.wire.Request.Cubes v ends)

/-- [nunatak_stateless::keygen::coordinator::CUBED]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.CUBED : Std.U8 := 5#u8

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_vector]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_vector
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (step : Std.Usize)
  (values : alloc.vec.Vec Std.U32)
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let length ←
    if step = 0#usize
    then keygen.key.VALUES + keygen.key.RHO_VALUES
    else ok params.COMMIT_LEN
  let i := alloc.vec.Vec.len values
  if i != length
  then ok (false, self)
  else
    let kept ←
      if step = 0#usize
      then Array.index_usize self.circuit.cubes j
      else Array.index_usize self.circuit.tees j
    let other : Bool ←
      match kept with
      | none => ok false
      | some p =>
        let (old, _) := p
        alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 old values
    if other
    then
      let a ← Array.index_usize self.circuit.on_line step
      let b ← Array.index_usize a j
      if b
      then
        let self1 ← keygen.coordinator.Coordinator.name self j
        ok (true, self1)
      else
        let i1 ← 1#usize + step
        let self1 ←
          keygen.coordinator.circuit.Coordinator.given_again self j i1
        massert ((¬ (step = 0#usize)) || (j < 4#usize))
        if step = 0#usize
        then
          let (o, index_mut_back) ← Array.index_mut_usize self1.circuit.cubes j
          let a1 := index_mut_back o
          let a2 ← Array.update a1 j (some (values, tags1))
          let self2 ←
            keygen.coordinator.Coordinator.reach
              { self1 with circuit := { self1.circuit with cubes := a2 } } j
              keygen.coordinator.CUBED
          ok (true, self2)
        else
          massert (j < 4#usize)
          let (o, index_mut_back) ← Array.index_mut_usize self1.circuit.tees j
          let a1 := index_mut_back o
          let a2 ← Array.update a1 j (some (values, tags1))
          let self2 ←
            keygen.coordinator.Coordinator.reach
              { self1 with circuit := { self1.circuit with tees := a2 } } j
              keygen.coordinator.KEYED
          ok (true, self2)
    else
      let i1 ← 1#usize + step
      let self1 ← keygen.coordinator.circuit.Coordinator.given_again self j i1
      massert ((¬ (step = 0#usize)) || (j < 4#usize))
      if step = 0#usize
      then
        let (o, index_mut_back) ← Array.index_mut_usize self1.circuit.cubes j
        let a := index_mut_back o
        let a1 ← Array.update a j (some (values, tags1))
        let self2 ←
          keygen.coordinator.Coordinator.reach
            { self1 with circuit := { self1.circuit with cubes := a1 } } j
            keygen.coordinator.CUBED
        ok (true, self2)
      else
        massert (j < 4#usize)
        let (o, index_mut_back) ← Array.index_mut_usize self1.circuit.tees j
        let a := index_mut_back o
        let a1 ← Array.update a j (some (values, tags1))
        let self2 ←
          keygen.coordinator.Coordinator.reach
            { self1 with circuit := { self1.circuit with tees := a1 } } j
            keygen.coordinator.KEYED
        ok (true, self2)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_opening]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.weigh_opening
  (self : keygen.coordinator.Coordinator) (step : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let vectors ←
    if step = 0#usize
    then keygen.coordinator.values_of self.circuit.cubes
    else keygen.coordinator.values_of self.circuit.tees
  let (o, self1) ←
    keygen.coordinator.circuit.Coordinator.name_off_line self vectors
  match o with
  | none => ok self1
  | some found =>
    let (pair, met) := found
    let (_, index_mut_back) ← Array.index_mut_usize self1.circuit.on_line step
    let i ← Array.index_usize pair 0#usize
    let o1 ← Array.index_usize vectors i
    let i1 ← Array.index_usize pair 1#usize
    let o2 ← Array.index_usize vectors i1
    match o1 with
    | none =>
      let a := index_mut_back met
      ok { self1 with circuit := { self1.circuit with on_line := a } }
    | some x =>
      match o2 with
      | none =>
        let a := index_mut_back met
        ok { self1 with circuit := { self1.circuit with on_line := a } }
      | some y =>
        let s ← lift (Array.to_slice pair)
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U32) x ()
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U32) y ()
        let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
        let value ← engine.interpolate s s3 0#u32
        if step = 0#usize
        then
          let a := index_mut_back met
          ok
            {
              self1
                with
                circuit := { self1.circuit with on_line := a, o3 := value }
            }
        else
          let a := index_mut_back met
          ok
            {
              self1
                with
                circuit := { self1.circuit with on_line := a, tee := value }
            }

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::replies]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.replies
  (self : keygen.coordinator.Coordinator) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let v ← Array.index_usize self.circuit.opened 0#usize
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
  let v2 ← Array.index_usize self.circuit.opened 1#usize
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v2
  let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.circuit.o3
  let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.circuit.tee
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ v1, v3, v4, v5 ] : Array
      (alloc.vec.Vec Std.U32) 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::final_holds]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.final_holds
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (sig : Slice Std.U8)
  :
  Result Bool
  := do
  let v ← keygen.coordinator.circuit.Coordinator.replies self
  let s := alloc.vec.Vec.deref v
  let o ← keygen.ending self.pi self.lambda s
  match o with
  | none => ok false
  | some p =>
    let (_, body) := p
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
    let s2 := alloc.vec.Vec.deref body
    keygen.seeds.signed self.ids self.pi j s1 s2 sig

/-- [nunatak_stateless::keygen::coordinator::SIGNED]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.coordinator.SIGNED : Std.U8 := 7#u8

/-- [nunatak_stateless::keygen::coordinator::given_fits]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.given_fits
  (g : keygen.wire.Given) («from» : Std.Usize) : Result Bool := do
  let body ← keygen.key.given_len g.full
  if g.from = «from»
  then
    if g.to != «from»
    then
      if g.about != «from»
      then
        if g.about != g.to
        then
          let i := alloc.vec.Vec.len g.body
          let i1 ← body + keygen.wire.TAG
          ok (i = i1)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::part_due]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.part_due
  (self : keygen.coordinator.Coordinator) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result Bool
  := do
  let a ← Array.index_usize self.dealt.served «from»
  let i ← Array.index_usize a «to»
  let i1 ← Array.index_usize self.dealt.version «to»
  if i != i1
  then ok true
  else
    let a1 ← Array.index_usize self.dealt.unseen «to»
    Array.index_usize a1 «from»

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_given]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.keep_given_loop.body
  (v : alloc.vec.Vec keygen.wire.Given) (g : keygen.wire.Given)
  (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.wire.Given)) (keygen.wire.Given × (alloc.vec.Vec
    keygen.wire.Given)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, rest))
  | some k =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.wire.Given) v k
    if x.from != g.from
    then
      let g1 ← keygen.wire.Given.Insts.CoreCloneClone.clone x
      let rest1 ← alloc.vec.Vec.push rest g1
      ok (cont (iter1, rest1))
    else
      if x.to != g.to
      then
        let g1 ← keygen.wire.Given.Insts.CoreCloneClone.clone x
        let rest1 ← alloc.vec.Vec.push rest g1
        ok (cont (iter1, rest1))
      else
        if x.about != g.about
        then
          let g1 ← keygen.wire.Given.Insts.CoreCloneClone.clone x
          let rest1 ← alloc.vec.Vec.push rest g1
          ok (cont (iter1, rest1))
        else
          if x.full != g.full
          then
            let g1 ← keygen.wire.Given.Insts.CoreCloneClone.clone x
            let rest1 ← alloc.vec.Vec.push rest g1
            ok (cont (iter1, rest1))
          else ok (cont (iter1, rest))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_given]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.keep_given_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.wire.Given)
  (g : keygen.wire.Given) (rest : alloc.vec.Vec keygen.wire.Given) :
  Result (keygen.wire.Given × (alloc.vec.Vec keygen.wire.Given))
  := do
  loop
    (fun (iter1, rest1) =>
      keygen.coordinator.ending.Coordinator.keep_given_loop.body v g iter1
      rest1)
    (iter, rest)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_given]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.keep_given
  (self : keygen.coordinator.Coordinator) (g : keygen.wire.Given) :
  Result keygen.coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.ending.given
  let (g1, rest) ←
    keygen.coordinator.ending.Coordinator.keep_given_loop
      { start := 0#usize, «end» := i } self.ending.given g (alloc.vec.Vec.new
      keygen.wire.Given)
  let rest1 ← alloc.vec.Vec.push rest g1
  ok { self with ending := { self.ending with given := rest1 } }

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_all_given]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.keep_all_given_loop.body
  («from» : Std.Usize) (given : Slice keygen.wire.Given)
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let g ← Slice.index_usize given k
    let b ← keygen.coordinator.given_fits g «from»
    if b
    then
      let g1 ← Slice.index_usize given k
      let b1 ← keygen.coordinator.ending.Coordinator.part_due self g1.to «from»
      if b1
      then ok (cont (iter1, self))
      else
        let g2 ← Slice.index_usize given k
        let g3 ← keygen.wire.Given.Insts.CoreCloneClone.clone g2
        let self1 ← keygen.coordinator.ending.Coordinator.keep_given self g3
        ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_all_given]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.keep_all_given_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) («from» : Std.Usize)
  (given : Slice keygen.wire.Given) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.ending.Coordinator.keep_all_given_loop.body «from»
      given iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_all_given]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.keep_all_given
  (self : keygen.coordinator.Coordinator) («from» : Std.Usize)
  (given : Slice keygen.wire.Given) :
  Result keygen.coordinator.Coordinator
  := do
  let i := Slice.len given
  keygen.coordinator.ending.Coordinator.keep_all_given_loop
    { start := 0#usize, «end» := i } self «from» given

/-- [nunatak_stateless::keygen::coordinator::circuit::{nunatak_stateless::keygen::coordinator::Coordinator}::take_final]:
    Source: 'nunatak-stateless/src/keygen/coordinator/circuit.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.circuit.Coordinator.take_final
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (sig : alloc.vec.Vec Std.U8) (given : alloc.vec.Vec keygen.wire.Given)
  (repaired : Bool) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.deref sig
  let b ← keygen.coordinator.circuit.Coordinator.final_holds self j s
  massert ((¬ b) || (j < 4#usize))
  if b
  then
    let (o, index_mut_back) ← Array.index_mut_usize self.circuit.finals j
    let a := index_mut_back o
    let a1 ← Array.update a j (some sig)
    let (d, c) ←
      if repaired
      then
        do
        let a2 ← Array.update self.chosen.holders j true
        let a3 := Array.repeat 4#usize false
        let a4 ← Array.update self.dealt.unseen j a3
        ok ({ self.dealt with unseen := a4 },
          { self.chosen with holders := a2 })
      else ok (self.dealt, self.chosen)
    let s1 := alloc.vec.Vec.deref given
    let self1 ←
      keygen.coordinator.ending.Coordinator.keep_all_given
        {
          self
            with
            dealt := d,
            chosen := c,
            circuit := { self.circuit with finals := a1 }
        } j s1
    let self2 ←
      keygen.coordinator.Coordinator.reach self1 j keygen.coordinator.SIGNED
    ok (true, self2)
  else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_given]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.drop_given_loop.body
  (v : alloc.vec.Vec keygen.wire.Given) (party1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.wire.Given)) (alloc.vec.Vec keygen.wire.Given))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some k =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.wire.Given) v k
    if x.from != party1
    then
      if x.to != party1
      then
        let g ← keygen.wire.Given.Insts.CoreCloneClone.clone x
        let rest1 ← alloc.vec.Vec.push rest g
        ok (cont (iter1, rest1))
      else ok (cont (iter1, rest))
    else ok (cont (iter1, rest))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_given]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.drop_given_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.wire.Given)
  (party1 : Std.Usize) (rest : alloc.vec.Vec keygen.wire.Given) :
  Result (alloc.vec.Vec keygen.wire.Given)
  := do
  loop
    (fun (iter1, rest1) =>
      keygen.coordinator.ending.Coordinator.drop_given_loop.body v party1 iter1
      rest1)
    (iter, rest)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_given]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.drop_given
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.ending.given
  let rest ←
    keygen.coordinator.ending.Coordinator.drop_given_loop
      { start := 0#usize, «end» := i } self.ending.given party1
      (alloc.vec.Vec.new keygen.wire.Given)
  ok { self with ending := { self.ending with given := rest } }

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_given_by]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.drop_given_by_loop.body
  (v : alloc.vec.Vec keygen.wire.Given) (party1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.wire.Given)) (alloc.vec.Vec keygen.wire.Given))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some k =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.wire.Given) v k
    if x.from != party1
    then
      let g ← keygen.wire.Given.Insts.CoreCloneClone.clone x
      let rest1 ← alloc.vec.Vec.push rest g
      ok (cont (iter1, rest1))
    else ok (cont (iter1, rest))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_given_by]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.drop_given_by_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.wire.Given)
  (party1 : Std.Usize) (rest : alloc.vec.Vec keygen.wire.Given) :
  Result (alloc.vec.Vec keygen.wire.Given)
  := do
  loop
    (fun (iter1, rest1) =>
      keygen.coordinator.ending.Coordinator.drop_given_by_loop.body v party1
      iter1 rest1)
    (iter, rest)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_given_by]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.drop_given_by
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.ending.given
  let rest ←
    keygen.coordinator.ending.Coordinator.drop_given_by_loop
      { start := 0#usize, «end» := i } self.ending.given party1
      (alloc.vec.Vec.new keygen.wire.Given)
  ok { self with ending := { self.ending with given := rest } }

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_delivery]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_delivery_loop.body
  (self : keygen.coordinator.Coordinator)
  (iter : core.ops.range.Range Std.Usize) (due : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, due))
  | some j =>
    if due
    then ok (cont (iter1, true))
    else let due1 ← Array.index_usize self.ending.due j
         ok (cont (iter1, due1))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_delivery]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_delivery_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (due : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, due1) =>
      keygen.coordinator.ending.Coordinator.after_delivery_loop.body self iter1
      due1)
    (iter, due)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_delivery]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_delivery
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let (self1, due) ←
    keygen.coordinator.ending.Coordinator.after_delivery_loop
      { start := 0#usize, «end» := params.PARTIES } self false
  let b ← alloc.vec.Vec.is_empty Global self1.ending.wanted
  if b
  then
    if due
    then ok { self1 with stage := keygen.coordinator.Stage.Deliver }
    else ok { self1 with stage := keygen.coordinator.Stage.Done }
  else ok { self1 with stage := keygen.coordinator.Stage.Tags }

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::make_due]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.make_due
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let b ← Array.index_usize self.named j
  let a ← Array.update self.ending.due j (¬ b)
  let a1 ← Array.update self.ending.held j false
  let a2 ← Array.update self.ending.asked j false
  let a3 ← Array.update self.ending.tries j 0#usize
  ok
    {
      self
        with
        ending :=
          { self.ending with due := a, held := a1, asked := a2, tries := a3 }
    }

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::begin_delivery]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.begin_delivery_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let o1 ← Array.index_usize self.circuit.finals j
    let b := core.option.Option.is_some o1
    if b
    then
      let self1 ← keygen.coordinator.ending.Coordinator.make_due self j
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::begin_delivery]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.begin_delivery_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.ending.Coordinator.begin_delivery_loop.body iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::begin_delivery]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.begin_delivery
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let self1 ←
    keygen.coordinator.ending.Coordinator.begin_delivery_loop
      { start := 0#usize, «end» := params.PARTIES }
      { self with rounds := 0#usize }
  keygen.coordinator.ending.Coordinator.after_delivery self1

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Stamps}::put]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Stamps.put
  (self : keygen.coordinator.Stamps) (pi : Array Std.U8 64#usize)
  (message : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × keygen.coordinator.Stamps)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice pi)
  let c1 ← bytes.Code.fixed c s
  let a ← lift (core.num.U64.to_le_bytes self.count)
  let s1 ← lift (Array.to_slice a)
  let place ← bytes.Code.fixed c1 s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 12#usize [
        107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 115#u8, 116#u8,
        97#u8, 109#u8, 112#u8
        ]))
  let s3 := alloc.vec.Vec.deref place.bytes
  let stamp ← oracle.derive self.fresh s2 s3
  let s4 ← lift (Array.to_slice stamp)
  ct.open_slice core.marker.CopyU8 s4
  let i ← lift (core.num.U64.wrapping_add self.count 1#u64)
  let v ← keygen.wire.stamped stamp message
  ok (v, { self with count := i })

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::deliveries]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.deliveries_loop0_loop0.body
  (v : alloc.vec.Vec keygen.wire.Given) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (given : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.wire.Given)) (alloc.vec.Vec keygen.wire.Given))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done given)
  | some k =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.wire.Given) v k
    if g.to = j
    then
      let g1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keygen.wire.Given) v k
      let g2 ← keygen.wire.Given.Insts.CoreCloneClone.clone g1
      let given1 ← alloc.vec.Vec.push given g2
      ok (cont (iter1, given1))
    else ok (cont (iter1, given))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::deliveries]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.deliveries_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.wire.Given)
  (j : Std.Usize) (given : alloc.vec.Vec keygen.wire.Given) :
  Result (alloc.vec.Vec keygen.wire.Given)
  := do
  loop
    (fun (iter1, given1) =>
      keygen.coordinator.ending.Coordinator.deliveries_loop0_loop0.body v j
      iter1 given1)
    (iter, given)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::deliveries]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.deliveries_loop0.body
  (a : Array Std.U8 64#usize) (e : keygen.coordinator.Ending)
  (finals : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (s : keygen.coordinator.Stamps)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Stamps × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8)))) (keygen.coordinator.Ending × keygen.coordinator.Stamps ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, s, out))
  | some j =>
    let b ← Array.index_usize e.due j
    if b
    then
      let i := alloc.vec.Vec.len e.given
      let given ←
        keygen.coordinator.ending.Coordinator.deliveries_loop0_loop0
          { start := 0#usize, «end» := i } e.given j (alloc.vec.Vec.new
          keygen.wire.Given)
      let v ←
        alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × (alloc.vec.Vec
          Std.U8))) finals
      let b1 ← Array.index_usize e.asked j
      let v1 ← keygen.wire.Delivery.encode { finals := v, given, last := b1 }
      let s1 := alloc.vec.Vec.deref v1
      let (bytes1, s2) ← keygen.coordinator.Stamps.put s a s1
      let s3 := alloc.vec.Vec.deref bytes1
      let a1 ← keygen.wire.answers a j s3
      let a2 ← Array.update s2.awaited j (some a1)
      let out1 ← alloc.vec.Vec.push out (j, bytes1)
      ok (cont (iter1, { s2 with awaited := a2 }, out1))
    else ok (cont (iter1, s, out))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::deliveries]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.deliveries_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (e : keygen.coordinator.Ending) (s : keygen.coordinator.Stamps)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (finals : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (keygen.coordinator.Ending × keygen.coordinator.Stamps ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, s1, out1) =>
      keygen.coordinator.ending.Coordinator.deliveries_loop0.body a e finals
      iter1 s1 out1)
    (iter, s, out)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::deliveries]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.deliveries
  (self : keygen.coordinator.Coordinator) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) ×
    keygen.coordinator.Coordinator)
  := do
  let finals ←
    keygen.coordinator.first_signatures self.circuit.finals params.PARTIES
  let (e, s, out) ←
    keygen.coordinator.ending.Coordinator.deliveries_loop0
      { start := 0#usize, «end» := params.PARTIES } self.pi self.ending
      self.stamps (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)))
      finals
  ok (out, { self with ending := e, stamps := s })

/-- [nunatak_stateless::keygen::coordinator::REFUSALS]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.coordinator.REFUSALS : Std.Usize := 256#usize

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_refusal]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.keep_refusal
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize) (e : Abort) :
  Result keygen.coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.refusals
  let v ←
    if i >= keygen.coordinator.REFUSALS
    then
      do
      let i1 ← keygen.coordinator.REFUSALS / 2#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          (Std.Usize × Abort)) self.refusals { start := i1 }
      alloc.slice.Slice.to_vec (BuiltinClone (Std.Usize × Abort)) s
    else ok self.refusals
  let v1 ← alloc.vec.Vec.push v (party1, e)
  ok { self with refusals := v1 }

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Stamps}::close]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Stamps.close
  (self : keygen.coordinator.Stamps) (party1 : Std.Usize)
  (names : Array Std.U8 64#usize) :
  Result (Bool × keygen.coordinator.Stamps)
  := do
  let o ← Array.index_usize self.awaited party1
  let named ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) o (some
      names)
  if named
  then
    let a ← Array.update self.awaited party1 none
    ok (true, { self with awaited := a })
  else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::DELIVERIES]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.coordinator.DELIVERIES : Std.Usize := 3#usize

/-- [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Ask}::clone]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Ask.Insts.CoreCloneClone.clone
  (self : keygen.coordinator.Ask) : Result keygen.coordinator.Ask := do
  ok self

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Ask}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Ask.Insts.CoreCloneClone : core.clone.Clone
  keygen.coordinator.Ask := {
  clone := keygen.coordinator.Ask.Insts.CoreCloneClone.clone
}

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::has_set]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.has_set_loop.body
  (v : alloc.vec.Vec keygen.wire.Given) (g : Std.Usize) (p : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.wire.Given) v k
    if found
    then ok (cont (iter1, true))
    else
      if x.full
      then
        if x.from = g
        then
          if x.to = p
          then ok (cont (iter1, x.about = w))
          else ok (cont (iter1, false))
        else ok (cont (iter1, false))
      else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::has_set]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.has_set_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.wire.Given)
  (g : Std.Usize) (p : Std.Usize) (w : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) =>
      keygen.coordinator.ending.Coordinator.has_set_loop.body v g p w iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::has_set]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.has_set
  (self : keygen.coordinator.Coordinator) (g : Std.Usize) (p : Std.Usize)
  (w : Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.ending.given
  keygen.coordinator.ending.Coordinator.has_set_loop
    { start := 0#usize, «end» := i } self.ending.given g p w false

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::left_short]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.left_short_loop.body
  (self : keygen.coordinator.Coordinator) (g : Std.Usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (lacking : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lacking)
  | some w =>
    if lacking
    then ok (cont (iter1, true))
    else
      if w != g
      then
        if w != p
        then
          let b ← keygen.coordinator.ending.Coordinator.has_set self g p w
          ok (cont (iter1, ¬ b))
        else ok (cont (iter1, false))
      else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::left_short]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.left_short_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (g : Std.Usize) (p : Std.Usize)
  (lacking : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, lacking1) =>
      keygen.coordinator.ending.Coordinator.left_short_loop.body self g p iter1
      lacking1)
    (iter, lacking)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::left_short]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.left_short
  (self : keygen.coordinator.Coordinator) (g : Std.Usize) (p : Std.Usize) :
  Result Bool
  := do
  let lacking ←
    keygen.coordinator.ending.Coordinator.left_short_loop
      { start := 0#usize, «end» := params.PARTIES } self g p false
  let o ← Array.index_usize self.circuit.finals g
  let b := core.option.Option.is_none o
  let unable : Bool ←
    if b
    then ok true
    else keygen.coordinator.ending.Coordinator.part_due self p g
  if g != p
  then
    let b1 ← keygen.coordinator.ending.Coordinator.part_due self g p
    if b1
    then ok true
    else if lacking
         then ok unable
         else ok false
  else ok false

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::note_short]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.note_short_loop.body
  (p : Std.Usize) (whole : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let short : Bool ←
      if whole
      then ok false
      else keygen.coordinator.ending.Coordinator.left_short self g p
    let (a, index_mut_back) ← Array.index_mut_usize self.ending.short g
    let a1 ← Array.update a p short
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with ending := { self.ending with short := a2 } }))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::note_short]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.note_short_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (p : Std.Usize) (whole : Bool) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.ending.Coordinator.note_short_loop.body p whole iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::note_short]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.note_short
  (self : keygen.coordinator.Coordinator) (p : Std.Usize) (whole : Bool) :
  Result keygen.coordinator.Coordinator
  := do
  keygen.coordinator.ending.Coordinator.note_short_loop
    { start := 0#usize, «end» := params.PARTIES } self p whole

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::want_sets]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.want_sets_loop0_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (v4 : alloc.vec.Vec keygen.wire.Given)
  (a17 : Array Bool 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array (Array Bool 4#usize) 4#usize) (a20 : Array Bool 4#usize)
  (a21 : Array Std.Usize 4#usize) (o : Option Std.Usize) (i : Std.Usize)
  (b3 : Bool) (i1 : Std.Usize) (v5 : alloc.vec.Vec (Std.Usize × Abort))
  (s2 : keygen.coordinator.Stamps) (c1 : keygen.coordinator.Counts)
  (p : Std.Usize) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c2 : keygen.coordinator.Circuit)
  (v6 : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Circuit × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.Usize))) (keygen.coordinator.Circuit × (alloc.vec.Vec (Std.Usize ×
    Std.Usize × Std.Usize))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (c2, v6))
  | some g =>
    let (c3, iter2, giver) ←
      if g != p
      then
        if g != w
        then
          if w != p
          then
            do
            let b4 ← Array.index_usize a9 g
            let (c4, b5) ←
              if b4
              then ok (c2, false)
              else
                do
                let o2 ← Array.index_usize c2.finals g
                let giver1 := core.option.Option.is_some o2
                ok (c2, giver1)
            ok (c4, iter1, b5)
          else ok (c2, iter1, false)
        else ok (c2, iter1, false)
      else ok (c2, iter1, false)
    if giver
    then
      let b4 ←
        keygen.coordinator.ending.Coordinator.part_due
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt := d,
            chosen := c,
            circuit := c3,
            ending :=
              {
                given := v4,
                wanted := v6,
                due := a17,
                held := a18,
                short := a19,
                asked := a20,
                tries := a21,
                repairing := o,
                forward_rounds := i,
                gave := b3
              },
            rounds := i1,
            refusals := v5,
            stamps := s2,
            counts := c1
          } p g
      if b4
      then ok (cont (iter2, c3, v6))
      else
        let b5 ←
          keygen.coordinator.ending.Coordinator.has_set
            {
              ids := a,
              pi := a1,
              key := v,
              secret := v1,
              coordinators := v2,
              stage := s,
              paused := s1,
              asked := a2,
              sent := a3,
              sent_whole := a4,
              replies := a5,
              shown := v3,
              shown_version := a6,
              marks_due := a7,
              took_over := b,
              marks := a8,
              named := a9,
              «open» := a10,
              whole := a11,
              misses := a12,
              fails := a13,
              level := a14,
              best := a15,
              moved := b1,
              idle := b2,
              lambda := a16,
              dealt := d,
              chosen := c,
              circuit := c3,
              ending :=
                {
                  given := v4,
                  wanted := v6,
                  due := a17,
                  held := a18,
                  short := a19,
                  asked := a20,
                  tries := a21,
                  repairing := o,
                  forward_rounds := i,
                  gave := b3
                },
              rounds := i1,
              refusals := v5,
              stamps := s2,
              counts := c1
            } g p w
        if b5
        then ok (cont (iter2, c3, v6))
        else let v7 ← alloc.vec.Vec.push v6 (g, p, w)
             ok (cont (iter2, c3, v7))
    else ok (cont (iter2, c3, v6))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::want_sets]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.want_sets_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (v4 : alloc.vec.Vec keygen.wire.Given)
  (v5 : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (a17 : Array Bool 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array (Array Bool 4#usize) 4#usize) (a20 : Array Bool 4#usize)
  (a21 : Array Std.Usize 4#usize) (o : Option Std.Usize) (i : Std.Usize)
  (b3 : Bool) (i1 : Std.Usize) (v6 : alloc.vec.Vec (Std.Usize × Abort))
  (s2 : keygen.coordinator.Stamps) (c2 : keygen.coordinator.Counts)
  (p : Std.Usize) (w : Std.Usize) :
  Result (keygen.coordinator.Circuit × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.Usize)))
  := do
  loop
    (fun (iter1, c3, v7) =>
      keygen.coordinator.ending.Coordinator.want_sets_loop0_loop0.body a a1 v
      v1 v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16
      d c v4 a17 a18 a19 a20 a21 o i b3 i1 v6 s2 c2 p w iter1 c3 v7)
    (iter, c1, v5)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::want_sets]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.want_sets_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (v4 : alloc.vec.Vec keygen.wire.Given)
  (a17 : Array Bool 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array (Array Bool 4#usize) 4#usize) (a20 : Array Bool 4#usize)
  (a21 : Array Std.Usize 4#usize) (o : Option Std.Usize) (i : Std.Usize)
  (b3 : Bool) (i1 : Std.Usize) (v5 : alloc.vec.Vec (Std.Usize × Abort))
  (s2 : keygen.coordinator.Stamps) (c1 : keygen.coordinator.Counts)
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c2 : keygen.coordinator.Circuit)
  (v6 : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Circuit × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.Usize))) (keygen.coordinator.Circuit × (alloc.vec.Vec (Std.Usize ×
    Std.Usize × Std.Usize))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (c2, v6))
  | some w =>
    let (c3, v7) ←
      keygen.coordinator.ending.Coordinator.want_sets_loop0_loop0
        { start := 0#usize, «end» := params.PARTIES } a a1 v v1 v2 s s1 a2 a3
        a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d c c2 v4 v6
        a17 a18 a19 a20 a21 o i b3 i1 v5 s2 c1 p w
    ok (cont (iter1, c3, v7))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::want_sets]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.want_sets_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (v4 : alloc.vec.Vec keygen.wire.Given)
  (v5 : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (a17 : Array Bool 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array (Array Bool 4#usize) 4#usize) (a20 : Array Bool 4#usize)
  (a21 : Array Std.Usize 4#usize) (o : Option Std.Usize) (i : Std.Usize)
  (b3 : Bool) (i1 : Std.Usize) (v6 : alloc.vec.Vec (Std.Usize × Abort))
  (s2 : keygen.coordinator.Stamps) (c2 : keygen.coordinator.Counts)
  (p : Std.Usize) :
  Result (keygen.coordinator.Circuit × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.Usize)))
  := do
  loop
    (fun (iter1, c3, v7) =>
      keygen.coordinator.ending.Coordinator.want_sets_loop0.body a a1 v v1 v2 s
      s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d c v4
      a17 a18 a19 a20 a21 o i b3 i1 v6 s2 c2 p iter1 c3 v7)
    (iter, c1, v5)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::want_sets]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.want_sets
  (self : keygen.coordinator.Coordinator) (p : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let self1 ← keygen.coordinator.ending.Coordinator.note_short self p false
  let a ← Array.update self1.ending.asked p true
  let (c, v) ←
    keygen.coordinator.ending.Coordinator.want_sets_loop0
      { start := 0#usize, «end» := params.PARTIES } self1.ids self1.pi
      self1.key self1.secret self1.coordinators self1.stage self1.paused
      self1.asked self1.sent self1.sent_whole self1.replies self1.shown
      self1.shown_version self1.marks_due self1.took_over self1.marks
      self1.named self1.open self1.whole self1.misses self1.fails self1.level
      self1.best self1.moved self1.idle self1.lambda self1.dealt self1.chosen
      self1.circuit self1.ending.given self1.ending.wanted self1.ending.due
      self1.ending.held self1.ending.short a self1.ending.tries
      self1.ending.repairing self1.ending.forward_rounds self1.ending.gave
      self1.rounds self1.refusals self1.stamps self1.counts p
  ok
    {
      self1
        with
        circuit := c, ending := { self1.ending with wanted := v, asked := a }
    }

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::delivered]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.delivered
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize)
  (names : Array Std.U8 64#usize) (outcome : core.result.Result Unit Abort) :
  Result keygen.coordinator.Coordinator
  := do
  if party1 >= params.PARTIES
  then ok self
  else
    let b ← Array.index_usize self.ending.due party1
    if b
    then
      let (b1, s) ← keygen.coordinator.Stamps.close self.stamps party1 names
      if b1
      then
        let a := Array.repeat 4#usize none
        let self1 ←
          match outcome with
          | core.result.Result.Ok _ =>
            do
            let (_, index_mut_back) ←
              Array.index_mut_usize self.ending.due party1
            let (_, index_mut_back1) ←
              Array.index_mut_usize self.ending.held party1
            let b2 ← Array.index_usize self.ending.asked party1
            if b2
            then
              let a1 := index_mut_back1 true
              let a2 := index_mut_back false
              ok
                {
                  self
                    with
                    asked := a,
                    ending := { self.ending with due := a2, held := a1 },
                    stamps := s
                }
            else
              let a1 := index_mut_back false
              let a2 := index_mut_back1 true
              keygen.coordinator.ending.Coordinator.note_short
                {
                  self
                    with
                    asked := a,
                    ending := { self.ending with due := a1, held := a2 },
                    stamps := s
                } party1 true
          | core.result.Result.Err a1 =>
            match a1 with
            | Abort.Malformed =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Malformed
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Order =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Order
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Link =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Link
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Fact =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Fact
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Proof =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Proof
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Tag =>
              do
              let b2 ← Array.index_usize self.ending.asked party1
              if b2
              then
                let self2 ←
                  keygen.coordinator.Coordinator.keep_refusal
                    { self with asked := a, stamps := s } party1 Abort.Tag
                let i ← Array.index_usize self2.ending.tries party1
                let i1 ← i + 1#usize
                let a2 ← Array.update self2.ending.tries party1 i1
                let i2 ← Array.index_usize a2 party1
                let a3 ←
                  Array.update self2.ending.due party1 (i2 <
                    keygen.coordinator.DELIVERIES)
                ok
                  {
                    self2
                      with
                      ending := { self2.ending with due := a3, tries := a2 }
                  }
              else
                keygen.coordinator.ending.Coordinator.want_sets
                  { self with asked := a, stamps := s } party1
            | Abort.Claim =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Claim
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Verify =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Verify
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Cache =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Cache
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Key =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Key
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
            | Abort.Unapproved =>
              do
              let self2 ←
                keygen.coordinator.Coordinator.keep_refusal
                  { self with asked := a, stamps := s } party1 Abort.Unapproved
              let i ← Array.index_usize self2.ending.tries party1
              let i1 ← i + 1#usize
              let a2 ← Array.update self2.ending.tries party1 i1
              let i2 ← Array.index_usize a2 party1
              let a3 ←
                Array.update self2.ending.due party1 (i2 <
                  keygen.coordinator.DELIVERIES)
              ok
                {
                  self2
                    with
                    ending := { self2.ending with due := a3, tries := a2 }
                }
        keygen.coordinator.ending.Coordinator.after_delivery self1
      else ok { self with stamps := s }
    else ok self

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::tags_ask]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.tags_ask_loop.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ask : Option keygen.coordinator.Ask)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    keygen.coordinator.Ask)) (Option keygen.coordinator.Ask))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ask)
  | some k =>
    let (g, «to», about) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) v k
    if g = j
    then
      let b := core.option.Option.is_none ask
      if b
      then ok (cont (iter1, some (keygen.coordinator.Ask.Tags «to» about)))
      else ok (cont (iter1, ask))
    else ok (cont (iter1, ask))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::tags_ask]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.tags_ask_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) (j : Std.Usize)
  (ask : Option keygen.coordinator.Ask) :
  Result (Option keygen.coordinator.Ask)
  := do
  loop
    (fun (iter1, ask1) =>
      keygen.coordinator.ending.Coordinator.tags_ask_loop.body v j iter1 ask1)
    (iter, ask)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::tags_ask]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.tags_ask
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (Option keygen.coordinator.Ask)
  := do
  let i := alloc.vec.Vec.len self.ending.wanted
  keygen.coordinator.ending.Coordinator.tags_ask_loop
    { start := 0#usize, «end» := i } self.ending.wanted j none

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::take_set]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.take_set_loop.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) (j : Std.Usize)
  («to» : Std.Usize) (about : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize
    × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some k =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) v k
    let b ←
      TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqUsize
        core.cmp.PartialEqUsize core.cmp.PartialEqUsize t (j, «to», about)
    if b
    then
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × Std.Usize)) v k
      let rest1 ← alloc.vec.Vec.push rest t1
      ok (cont (iter1, rest1))
    else ok (cont (iter1, rest))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::take_set]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.take_set_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) (j : Std.Usize)
  («to» : Std.Usize) (about : Std.Usize)
  (rest : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, rest1) =>
      keygen.coordinator.ending.Coordinator.take_set_loop.body v j «to» about
      iter1 rest1)
    (iter, rest)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::take_set]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.take_set
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) («to» : Std.Usize)
  (about : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.ending.wanted
  let rest ←
    keygen.coordinator.ending.Coordinator.take_set_loop
      { start := 0#usize, «end» := i } self.ending.wanted j «to» about
      (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.Usize))
  let (o, index_mut_back) ← Array.index_mut_usize self.replies j
  let (o1, o2) := core.option.Option.take o
  match o1 with
  | none =>
    let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
    let a1 ← Array.update a «to» true
    let a2 := index_mut_back o2
    let a3 := index_mut_back1 a1
    ok
      {
        self
          with
          replies := a2,
          ending := { self.ending with wanted := rest, short := a3 }
      }
  | some r =>
    match r with
    | keygen.wire.Reply.Hello _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Deal _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Accept _ _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Complaint _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Missing _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Forward _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Commit _ _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Proof _ _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Complain _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.ProofSig _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Ends _ _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Vector _ _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Final _ _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }
    | keygen.wire.Reply.Given g =>
      let b ← keygen.coordinator.given_fits g j
      if b
      then
        let b1 ←
          TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq core.cmp.PartialEqBool
            core.cmp.PartialEqUsize core.cmp.PartialEqUsize (g.full, 
            g.to, g.about) (true, «to», about)
        if b1
        then
          let a := index_mut_back o2
          keygen.coordinator.ending.Coordinator.keep_given
            {
              self
                with
                replies := a, ending := { self.ending with wanted := rest }
            } g
        else
          let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
          let a1 ← Array.update a «to» true
          let a2 := index_mut_back o2
          let a3 := index_mut_back1 a1
          ok
            {
              self
                with
                replies := a2,
                ending := { self.ending with wanted := rest, short := a3 }
            }
      else
        let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
        let a1 ← Array.update a «to» true
        let a2 := index_mut_back o2
        let a3 := index_mut_back1 a1
        ok
          {
            self
              with
              replies := a2,
              ending := { self.ending with wanted := rest, short := a3 }
          }
    | keygen.wire.Reply.Marks _ _ _ =>
      let (a, index_mut_back1) ← Array.index_mut_usize self.ending.short j
      let a1 ← Array.update a «to» true
      let a2 := index_mut_back o2
      let a3 := index_mut_back1 a1
      ok
        {
          self
            with
            replies := a2,
            ending := { self.ending with wanted := rest, short := a3 }
        }

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_tags_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let asked ← Array.index_usize self.asked j
    match asked with
    | none => ok (cont (iter1, self))
    | some a =>
      match a with
      | keygen.coordinator.Ask.Marks => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Hello => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Deal => ok (cont (iter1, self))
      | keygen.coordinator.Ask.List _ => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Forward _ => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Commit _ => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Prove => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Ends => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Sign => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Cubes => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Key => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Final => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Tags «to» about =>
        let self1 ←
          keygen.coordinator.ending.Coordinator.take_set self j «to» about
        ok (cont (iter1, self1))
      | keygen.coordinator.Ask.Repair => ok (cont (iter1, self))
      | keygen.coordinator.Ask.Pair => ok (cont (iter1, self))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_tags]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_tags_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.ending.Coordinator.after_tags_loop.body iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_tags]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_tags
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let self1 ←
    keygen.coordinator.ending.Coordinator.after_tags_loop
      { start := 0#usize, «end» := params.PARTIES } self
  keygen.coordinator.ending.Coordinator.after_delivery self1

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::repair_due]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.repair_due_loop.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (party1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c2 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (due : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Circuit × keygen.coordinator.Ending × (Array Bool
    4#usize)) (keygen.coordinator.Ending × (Array Bool 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, due))
  | some j =>
    let (c3, iter2, peer) ←
      if j != party1
      then
        do
        let b3 ← Array.index_usize a9 j
        let (c4, b4) ←
          if b3
          then ok (c2, false)
          else
            do
            let o1 ← Array.index_usize c2.finals j
            let peer1 := core.option.Option.is_some o1
            ok (c2, peer1)
        ok (c4, iter1, b4)
      else ok (c2, iter1, false)
    let b3 ←
      keygen.coordinator.ending.Coordinator.part_due
        {
          ids := a,
          pi := a1,
          key := v,
          secret := v1,
          coordinators := v2,
          stage := s,
          paused := s1,
          asked := a2,
          sent := a3,
          sent_whole := a4,
          replies := a5,
          shown := v3,
          shown_version := a6,
          marks_due := a7,
          took_over := b,
          marks := a8,
          named := a9,
          «open» := a10,
          whole := a11,
          misses := a12,
          fails := a13,
          level := a14,
          best := a15,
          moved := b1,
          idle := b2,
          lambda := a16,
          dealt := d,
          chosen := c,
          circuit := c3,
          ending := e,
          rounds := i,
          refusals := v4,
          stamps := s2,
          counts := c1
        } j party1
    let (e1, «open») ←
      if b3
      then ok (e, true)
      else
        do
        let b4 ←
          keygen.coordinator.ending.Coordinator.part_due
            {
              ids := a,
              pi := a1,
              key := v,
              secret := v1,
              coordinators := v2,
              stage := s,
              paused := s1,
              asked := a2,
              sent := a3,
              sent_whole := a4,
              replies := a5,
              shown := v3,
              shown_version := a6,
              marks_due := a7,
              took_over := b,
              marks := a8,
              named := a9,
              «open» := a10,
              whole := a11,
              misses := a12,
              fails := a13,
              level := a14,
              best := a15,
              moved := b1,
              idle := b2,
              lambda := a16,
              dealt := d,
              chosen := c,
              circuit := c3,
              ending := e,
              rounds := i,
              refusals := v4,
              stamps := s2,
              counts := c1
            } party1 j
        if b4
        then ok (e, true)
        else
          let a17 ← Array.index_usize e.short j
          let open1 ← Array.index_usize a17 party1
          ok (e, open1)
    let open1 ← if peer
                then ok «open»
                else ok false
    let a17 ← Array.update due j open1
    ok (cont (iter2, c3, e1, a17))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::repair_due]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.repair_due_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (party1 : Std.Usize)
  (due : Array Bool 4#usize) :
  Result (keygen.coordinator.Ending × (Array Bool 4#usize))
  := do
  loop
    (fun (iter1, c3, e1, due1) =>
      keygen.coordinator.ending.Coordinator.repair_due_loop.body a a1 v v1 v2 s
      s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d c i
      v4 s2 c2 party1 iter1 c3 e1 due1)
    (iter, c1, e, due)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::repair_due]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.repair_due
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize) :
  Result (Array Bool 4#usize)
  := do
  let due := Array.repeat 4#usize false
  if party1 >= params.PARTIES
  then ok due
  else
    let b ← Array.index_usize self.named party1
    if b
    then ok due
    else
      let (e, due1) ←
        keygen.coordinator.ending.Coordinator.repair_due_loop
          { start := 0#usize, «end» := params.PARTIES } self.ids self.pi
          self.key self.secret self.coordinators self.stage self.paused
          self.asked self.sent self.sent_whole self.replies self.shown
          self.shown_version self.marks_due self.took_over self.marks
          self.named self.open self.whole self.misses self.fails self.level
          self.best self.moved self.idle self.lambda self.dealt self.chosen
          self.circuit self.ending self.rounds self.refusals self.stamps
          self.counts party1 due
      let b1 ← Array.index_usize e.held party1
      let b2 : Bool ←
        if b1
        then
          do
          let a ← Array.index_usize self.dealt.unseen party1
          let b3 ← Array.index_usize a party1
          if b3
          then ok true
          else Array.index_usize self.dealt.hello_due party1
        else ok true
      Array.update due1 party1 b2

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::owes_repair]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.owes_repair
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize) :
  Result Bool
  := do
  let a ← keygen.coordinator.ending.Coordinator.repair_due self party1
  let a1 := Array.repeat 4#usize false
  core.array.equality.PartialEqArray.ne core.cmp.PartialEqBool a a1

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Stage> for nunatak_stateless::keygen::coordinator::Stage}::eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : keygen.coordinator.Stage) (other : keygen.coordinator.Stage) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Stage> for nunatak_stateless::keygen::coordinator::Stage}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
impl_def keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage :
  core.cmp.PartialEq keygen.coordinator.Stage keygen.coordinator.Stage := {
  eq := keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage
}

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::repair]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.repair
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  if party1 >= params.PARTIES
  then ok (false, self)
  else
    let b ←
      core.cmp.PartialEq.ne.trait_default
        keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage self.stage
        keygen.coordinator.Stage.Done
    if b
    then ok (false, self)
    else
      let b1 ← Array.index_usize self.named party1
      if b1
      then ok (false, self)
      else
        let b2 ← alloc.vec.Vec.is_empty Global self.circuit.tee
        if b2
        then ok (false, self)
        else
          let self1 ←
            keygen.coordinator.ending.Coordinator.drop_given_by self party1
          let (a, index_mut_back) ←
            Array.index_mut_usize self1.dealt.unseen party1
          let a1 ← Array.update a party1 true
          let a2 ← Array.update self1.ending.held party1 false
          let a3 := Array.repeat 4#usize none
          let a4 := index_mut_back a1
          ok (true,
            {
              self1
                with
                stage := keygen.coordinator.Stage.RepairHello,
                asked := a3,
                dealt := { self1.dealt with unseen := a4 },
                ending :=
                  {
                    self1.ending
                      with
                      held := a2,
                      repairing := (some party1),
                      forward_rounds := 0#usize,
                      gave := false
                  },
                rounds := 0#usize
            })

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::end_repair]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.end_repair
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  ok
    {
      self
        with
        stage := keygen.coordinator.Stage.Done,
        ending := { self.ending with repairing := none }
    }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::has_item]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.has_item_loop.body
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (i : Std.Usize)
  (a1 : Array (Array Std.U8 64#usize) 4#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    if found
    then ok (cont (iter1, true))
    else
      let a2 ← Array.index_usize a i
      let v ← Array.index_usize a2 j
      let (h, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (keygen.seeds.Header × keygen.seeds.Item)) v k
      let found1 ←
        core.array.equality.PartialEqArray.eq
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          h.table a1
      ok (cont (iter1, found1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::has_item]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.has_item_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (i : Std.Usize)
  (a1 : Array (Array Std.U8 64#usize) 4#usize) (j : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) =>
      keygen.coordinator.lists.Coordinator.has_item_loop.body a i a1 j iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::has_item]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.has_item
  (self : keygen.coordinator.Coordinator) (header : keygen.seeds.Header)
  (j : Std.Usize) :
  Result Bool
  := do
  let a ← Array.index_usize self.dealt.items header.from
  let v ← Array.index_usize a j
  let i := alloc.vec.Vec.len v
  keygen.coordinator.lists.Coordinator.has_item_loop
    { start := 0#usize, «end» := i } self.dealt.items header.from header.table
    j (header.from = j)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::supplied]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.supplied_loop0_loop0.body
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize) (j : Std.Usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some x =>
    if found
    then ok (cont (iter1, true))
    else
      let v ← Array.index_usize a j
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keygen.seeds.Forward) v x
      ok (cont (iter1, f.from != l))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::supplied]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.supplied_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize) (j : Std.Usize)
  (l : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) =>
      keygen.coordinator.lists.Coordinator.supplied_loop0_loop0.body a j l
      iter1 found1)
    (iter, found)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::supplied]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.supplied_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a17 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b3 : Bool)
  (a18 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b4 : Bool)
  (a19 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b5 : Bool) (b6 : Bool)
  (a20 : Array Bool 4#usize) (a21 : Array Bool 4#usize)
  (a22 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (j : Std.Usize)
  (need : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done all)
  | some k =>
    let (i1, l) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) need k
    let o2 ← keygen.seeds.listed_at v4 i1
    let found : Bool ←
      match o2 with
      | none => ok false
      | some «at» =>
        do
        let h ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            keygen.seeds.Header) v4 «at»
        keygen.coordinator.lists.Coordinator.has_item
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt := d,
            chosen :=
              {
                list := v4,
                accepts := a17,
                certificate := o,
                shown := b3,
                commits := a18,
                bound := b4,
                endings := a19,
                ended := b5,
                refuted := b6,
                holders := a20,
                missing := a21,
                forwards := a22,
                forwarded := a23
              },
            circuit := c,
            ending := e,
            rounds := i,
            refusals := v5,
            stamps := s2,
            counts := c1
          } h j
    let v6 ← Array.index_usize a22 j
    let i2 := alloc.vec.Vec.len v6
    let found1 ←
      keygen.coordinator.lists.Coordinator.supplied_loop0_loop0
        { start := 0#usize, «end» := i2 } a22 j l found
    if all
    then ok (cont (iter1, found1))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::supplied]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.supplied_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a17 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b3 : Bool)
  (a18 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b4 : Bool)
  (a19 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b5 : Bool) (b6 : Bool)
  (a20 : Array Bool 4#usize) (a21 : Array Bool 4#usize)
  (a22 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (j : Std.Usize)
  (need : alloc.vec.Vec (Std.Usize × Std.Usize)) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) =>
      keygen.coordinator.lists.Coordinator.supplied_loop0.body a a1 v v1 v2 s
      s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d v4
      a17 o b3 a18 b4 a19 b5 b6 a20 a21 a22 a23 c e i v5 s2 c1 j need iter1
      all1)
    (iter, all)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::supplied]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.supplied
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) : Result Bool := do
  let need ← keygen.seeds.needed self.chosen.list j
  let i := alloc.vec.Vec.len need
  keygen.coordinator.lists.Coordinator.supplied_loop0
    { start := 0#usize, «end» := i } self.ids self.pi self.key self.secret
    self.coordinators self.stage self.paused self.asked self.sent
    self.sent_whole self.replies self.shown self.shown_version self.marks_due
    self.took_over self.marks self.named self.open self.whole self.misses
    self.fails self.level self.best self.moved self.idle self.lambda 
    self.dealt self.chosen.list self.chosen.accepts self.chosen.certificate
    self.chosen.shown self.chosen.commits self.chosen.bound self.chosen.endings
    self.chosen.ended self.chosen.refuted self.chosen.holders
    self.chosen.missing self.chosen.forwards self.chosen.forwarded self.circuit
    self.ending self.rounds self.refusals self.stamps self.counts j need true

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::under_hello]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.under_hello
  (self : keygen.coordinator.Coordinator) («from» : Std.Usize)
  (item : keygen.seeds.Item) :
  Result Bool
  := do
  let o ← Array.index_usize self.dealt.hellos item.to
  match o with
  | none => ok false
  | some h =>
    if item.to != «from»
    then
      let v ← Array.index_usize h.keys «from»
      let s := alloc.vec.Vec.deref v
      let a ← keygen.seeds.key_hash s
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 item.key_hash
        a
    else ok false

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_forward]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_forward
  (self : keygen.coordinator.Coordinator) (h : Std.Usize) («to» : Std.Usize)
  (f : keygen.seeds.Forward) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let v ← keygen.seeds.shared self.chosen.list h «to»
  let i := alloc.vec.Vec.len v
  let length ← 32#usize * i
  if f.from != h
  then ok (false, self)
  else
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 f.list
        self.lambda
    if b
    then ok (false, self)
    else
      if f.item.to != «to»
      then ok (false, self)
      else
        let b1 ← keygen.coordinator.lists.Coordinator.under_hello self h f.item
        if b1
        then
          let i1 := alloc.vec.Vec.len f.item.masked
          if i1 != length
          then ok (false, self)
          else
            let b2 ← keygen.seeds.Forward.valid f self.ids self.pi
            if b2
            then
              let (a, index_mut_back) ←
                Array.index_mut_usize self.chosen.forwarded h
              let a1 ← Array.update a «to» true
              let (v1, index_mut_back1) ←
                Array.index_mut_usize self.chosen.forwards «to»
              let v2 ← alloc.vec.Vec.push v1 f
              let a2 := index_mut_back1 v2
              let a3 := index_mut_back a1
              let b3 ←
                keygen.coordinator.lists.Coordinator.supplied
                  {
                    self
                      with
                      chosen :=
                        { self.chosen with forwards := a2, forwarded := a3 }
                  } «to»
              let a4 ← Array.update self.chosen.missing «to» (¬ b3)
              let a5 ← Array.update self.dealt.fresh «to» true
              ok (true,
                {
                  self
                    with
                    moved := true,
                    dealt := { self.dealt with fresh := a5 },
                    chosen :=
                      {
                        self.chosen
                          with
                          missing := a4, forwards := a2, forwarded := a3
                      }
                })
            else ok (false, self)
        else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_missing]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_missing
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let known ← Array.index_usize self.chosen.missing j
  let b ← if known
          then ok self.moved
          else ok true
  let a ← Array.update self.chosen.missing j true
  let b1 ←
    keygen.coordinator.lists.Coordinator.supplied
      { self with moved := b, chosen := { self.chosen with missing := a } } j
  let a1 ← Array.update self.dealt.hello_due j b1
  let a2 ← Array.update self.dealt.fresh j false
  let a3 ← Array.update self.level j keygen.coordinator.NEW
  ok (true,
    {
      self
        with
        level := a3,
        moved := b,
        dealt := { self.dealt with hello_due := a1, fresh := a2 },
        chosen := { self.chosen with missing := a }
    })

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::proves]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.proves
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (c : keygen.seeds.Complaint) :
  Result Bool
  := do
  let o ← Array.index_usize self.dealt.hellos j
  match o with
  | none => ok false
  | some h =>
    if c.by = j
    then keygen.seeds.judge self.pi self.ids h self.chosen.list c
    else ok false

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complaint]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_complaint_loop0.body
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (j : Std.Usize) (i : Std.Usize) (i1 : keygen.seeds.Item)
  (iter : core.ops.range.Range Std.Usize) (dealt : Bool)
  (items : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item))) (Bool × (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dealt, items))
  | some k =>
    if dealt
    then
      let a1 ← Array.index_usize a i
      let v ← Array.index_usize a1 j
      let (_, i2) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (keygen.seeds.Header × keygen.seeds.Item)) v k
      let b ←
        core.cmp.PartialEq.ne.trait_default
          keygen.seeds.Item.Insts.CoreCmpPartialEqItem i2 i1
      if b
      then
        let a2 ← Array.index_usize a i
        let v1 ← Array.index_usize a2 j
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (keygen.seeds.Header × keygen.seeds.Item)) v1 k
        let p1 ←
          (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
        let items1 ← alloc.vec.Vec.push items p1
        ok (cont (iter1, true, items1))
      else ok (cont (iter1, true, items))
    else
      let a1 ← Array.index_usize a i
      let v ← Array.index_usize a1 j
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (keygen.seeds.Header × keygen.seeds.Item)) v k
      let p1 ← (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
      let items1 ← alloc.vec.Vec.push items p1
      ok (cont (iter1, false, items1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complaint]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_complaint_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (j : Std.Usize) (i : Std.Usize) (i1 : keygen.seeds.Item)
  (dealt : Bool)
  (items : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (Bool × (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)))
  := do
  loop
    (fun (iter1, dealt1, items1) =>
      keygen.coordinator.lists.Coordinator.take_complaint_loop0.body a j i i1
      iter1 dealt1 items1)
    (iter, dealt, items)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complaint]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_complaint_loop1.body
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize) (j : Std.Usize)
  (i : keygen.seeds.Item) (iter : core.ops.range.Range Std.Usize)
  (dealt : Bool) (forwards : alloc.vec.Vec keygen.seeds.Forward) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    keygen.seeds.Forward)) (alloc.vec.Vec keygen.seeds.Forward))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forwards)
  | some k =>
    if dealt
    then
      let v ← Array.index_usize a j
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keygen.seeds.Forward) v k
      let f1 ← keygen.seeds.Forward.Insts.CoreCloneClone.clone f
      let forwards1 ← alloc.vec.Vec.push forwards f1
      ok (cont (iter1, true, forwards1))
    else
      let v ← Array.index_usize a j
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keygen.seeds.Forward) v k
      let b ←
        core.cmp.PartialEq.ne.trait_default
          keygen.seeds.Item.Insts.CoreCmpPartialEqItem f.item i
      if b
      then
        let v1 ← Array.index_usize a j
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            keygen.seeds.Forward) v1 k
        let f2 ← keygen.seeds.Forward.Insts.CoreCloneClone.clone f1
        let forwards1 ← alloc.vec.Vec.push forwards f2
        ok (cont (iter1, false, forwards1))
      else ok (cont (iter1, false, forwards))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complaint]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_complaint_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize) (j : Std.Usize)
  (i : keygen.seeds.Item) (dealt : Bool)
  (forwards : alloc.vec.Vec keygen.seeds.Forward) :
  Result (alloc.vec.Vec keygen.seeds.Forward)
  := do
  loop
    (fun (iter1, dealt1, forwards1) =>
      keygen.coordinator.lists.Coordinator.take_complaint_loop1.body a j i
      iter1 dealt1 forwards1)
    (iter, dealt, forwards)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_complaint]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_complaint
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (c : keygen.seeds.Complaint) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let i ← self.counts.complaints + 1#usize
  let b ←
    keygen.coordinator.lists.Coordinator.proves
      { self with counts := { self.counts with complaints := i } } j c
  if b
  then
    let dealt := core.option.Option.is_some c.header
    let self1 ←
      keygen.coordinator.Coordinator.name
        { self with counts := { self.counts with complaints := i } } 
        c.accused
    let b1 : Bool ←
      if self1.chosen.refuted
      then ok true
      else
        do
        let o ← keygen.seeds.listed_at self1.chosen.list c.accused
        ok (core.option.Option.is_some o)
    let a ← Array.index_usize self1.dealt.items c.accused
    let v ← Array.index_usize a j
    let i1 := alloc.vec.Vec.len v
    let (dealt1, items) ←
      keygen.coordinator.lists.Coordinator.take_complaint_loop0
        { start := 0#usize, «end» := i1 } self1.dealt.items j c.accused 
        c.item dealt (alloc.vec.Vec.new (keygen.seeds.Header ×
        keygen.seeds.Item))
    let _ ← Array.index_usize self1.dealt.items c.accused
    massert (j < 4#usize)
    let (a1, index_mut_back) ←
      Array.index_mut_usize self1.dealt.items c.accused
    let (v1, index_mut_back1) ← Array.index_mut_usize a1 j
    let a2 := index_mut_back1 v1
    let a3 := index_mut_back a2
    let (a4, index_mut_back2) ← Array.index_mut_usize a3 c.accused
    let a5 ← Array.update a4 j items
    let v2 ← Array.index_usize self1.chosen.forwards j
    let i2 := alloc.vec.Vec.len v2
    let forwards ←
      keygen.coordinator.lists.Coordinator.take_complaint_loop1
        { start := 0#usize, «end» := i2 } self1.chosen.forwards j c.item dealt1
        (alloc.vec.Vec.new keygen.seeds.Forward)
    massert (j < 4#usize)
    let (v3, index_mut_back3) ← Array.index_mut_usize self1.chosen.forwards j
    let a6 := index_mut_back3 v3
    let a7 ← Array.update a6 j forwards
    let a8 := index_mut_back2 a5
    let b2 ←
      keygen.coordinator.lists.Coordinator.supplied
        {
          self1
            with
            dealt := { self1.dealt with items := a8 },
            chosen := { self1.chosen with refuted := b1, forwards := a7 }
        } j
    let a9 ← Array.update self1.chosen.missing j (¬ b2)
    let a10 ← Array.update self1.dealt.fresh j true
    ok (true,
      {
        self1
          with
          dealt := { self1.dealt with items := a8, fresh := a10 },
          chosen :=
            { self1.chosen with refuted := b1, missing := a9, forwards := a7 }
      })
  else ok (false, { self with counts := { self.counts with complaints := i } })

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::handed]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.handed
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let (_, index_mut_back) ← Array.index_mut_usize self.chosen.holders j
  let (_, index_mut_back1) ← Array.index_mut_usize self.chosen.missing j
  let o ← Array.index_usize self.circuit.finals j
  let b := core.option.Option.is_none o
  let d ←
    if b
    then
      do
      let a := Array.repeat 4#usize false
      let a1 ← Array.update self.dealt.unseen j a
      ok { self.dealt with unseen := a1 }
    else ok self.dealt
  let b1 ← Array.index_usize d.fresh j
  if b1
  then
    let a ← Array.update d.fresh j false
    let level ← Array.index_usize self.level j
    let a1 ←
      Array.update self.circuit.check.again j
        (Array.make 3#usize [
           level >= keygen.coordinator.ENDED, level >=
           keygen.coordinator.CUBED, level >= keygen.coordinator.KEYED
           ] : Array Bool 3#usize)
    let a2 := index_mut_back true
    let a3 := index_mut_back1 false
    ok
      {
        self
          with
          moved := true,
          dealt := { d with fresh := a },
          chosen := { self.chosen with holders := a2, missing := a3 },
          circuit :=
            {
              self.circuit
                with
                check := { self.circuit.check with again := a1 }
            }
      }
  else
    let a := index_mut_back true
    let a1 := index_mut_back1 false
    ok
      {
        self
          with
          dealt := d,
          chosen := { self.chosen with holders := a, missing := a1 }
      }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_accept]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_accept
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) («with» : Bool)
  (sig : alloc.vec.Vec Std.U8) (points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 97#u8, 99#u8, 99#u8, 101#u8, 112#u8, 116#u8 ]))
  let s1 ← lift (Array.to_slice self.lambda)
  let s2 := alloc.vec.Vec.deref sig
  let b ← keygen.seeds.signed self.ids self.pi j s s1 s2
  if b
  then
    let v ←
      keygen.coordinator.circuit.Coordinator.windows_sent self 0#usize «with»
    let s3 := alloc.vec.Vec.deref v
    let s4 := alloc.vec.Vec.deref points
    let b1 ← keygen.coordinator.shaped s3 j s4
    massert ((¬ b1) || (j < 4#usize))
    if b1
    then
      let (o, index_mut_back) ← Array.index_mut_usize self.chosen.accepts j
      let a := index_mut_back o
      let a1 ← Array.update a j (some sig)
      let self1 ←
        keygen.coordinator.circuit.Coordinator.keep_points
          { self with chosen := { self.chosen with accepts := a1 } } 0#usize j
          «with» points
      let self2 ← keygen.coordinator.lists.Coordinator.handed self1 j
      let self3 ←
        keygen.coordinator.Coordinator.reach self2 j
          keygen.coordinator.ACCEPTED
      ok (true, self3)
    else ok (false, self)
  else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::still_missing]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.still_missing
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) : Result Bool := do
  let b ← Array.index_usize self.chosen.missing j
  if b
  then let b1 ← keygen.coordinator.lists.Coordinator.supplied self j
       ok (¬ b1)
  else ok false

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::under_list]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.under_list
  (self : keygen.coordinator.Coordinator) (header : keygen.seeds.Header) :
  Result Bool
  := do
  keygen.seeds.under self.chosen.list header

/-- [nunatak_stateless::keygen::coordinator::lists::outlasts]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.outlasts
  (old : keygen.seeds.Header) (header : keygen.seeds.Header) (apart : Bool) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) old.table header.table
  if b
  then ok true
  else if apart
       then ok false
       else ok (old.draw > header.draw)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_item]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.keep_item_loop.body
  (header : keygen.seeds.Header) (item : keygen.seeds.Item)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (i1 : Std.Usize) (i2 : Std.U8)
  (a25 : Array (Array Std.U8 64#usize) 4#usize)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (v6 : alloc.vec.Vec Std.U8)
  (listed : Bool) (iter : core.ops.range.Range Std.Usize)
  (keep : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  (take : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item)) × Bool) ((alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keep, take))
  | some k =>
    let a26 ← Array.index_usize a22 header.from
    let v7 ← Array.index_usize a26 item.to
    let (old, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v7 k
    let b4 ←
      keygen.coordinator.lists.Coordinator.under_list
        {
          ids := a,
          pi := a1,
          key := v,
          secret := v1,
          coordinators := v2,
          stage := s,
          paused := s1,
          asked := a2,
          sent := a3,
          sent_whole := a4,
          replies := a5,
          shown := v3,
          shown_version := a6,
          marks_due := a7,
          took_over := b,
          marks := a8,
          named := a9,
          «open» := a10,
          whole := a11,
          misses := a12,
          fails := a13,
          level := a14,
          best := a15,
          moved := b1,
          idle := b2,
          lambda := a16,
          dealt :=
            {
              hellos := a17,
              hello_due := a18,
              version := a19,
              served := a20,
              headers := a21,
              items := a22,
              fresh := a23,
              unseen := a24,
              «open» := b3
            },
          chosen := c,
          circuit := c1,
          ending := e,
          rounds := i,
          refusals := v4,
          stamps := s2,
          counts := c2
        } old
    let stands ←
      keygen.coordinator.lists.outlasts old
        { «from» := i1, draw := i2, table := a25, hashes := v5, sig := v6 }
        (listed != b4)
    let take1 ← if take
                then ok (¬ stands)
                else ok false
    if stands
    then
      let a27 ← Array.index_usize a22 header.from
      let v8 ← Array.index_usize a27 item.to
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (keygen.seeds.Header × keygen.seeds.Item)) v8 k
      let p1 ← (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
      let keep1 ← alloc.vec.Vec.push keep p1
      ok (cont (iter1, keep1, take1))
    else
      if listed != b4
      then
        let a27 ← Array.index_usize a22 header.from
        let v8 ← Array.index_usize a27 item.to
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (keygen.seeds.Header × keygen.seeds.Item)) v8 k
        let p1 ←
          (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
        let keep1 ← alloc.vec.Vec.push keep p1
        ok (cont (iter1, keep1, take1))
      else ok (cont (iter1, keep, take1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_item]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.keep_item_loop
  (header : keygen.seeds.Header) (item : keygen.seeds.Item)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (i1 : Std.Usize) (i2 : Std.U8)
  (a25 : Array (Array Std.U8 64#usize) 4#usize)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (v6 : alloc.vec.Vec Std.U8)
  (listed : Bool)
  (keep : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  (take : Bool) :
  Result ((alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) × Bool)
  := do
  loop
    (fun (iter1, keep1, take1) =>
      keygen.coordinator.lists.Coordinator.keep_item_loop.body header item a a1
      v v1 v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2
      a16 a17 a18 a19 a20 a21 a22 a23 a24 b3 c c1 e i v4 s2 c2 i1 i2 a25 v5 v6
      listed iter1 keep1 take1)
    (iter, keep, take)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::keep_item]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.keep_item
  (self : keygen.coordinator.Coordinator) (header : keygen.seeds.Header)
  (item : keygen.seeds.Item) :
  Result keygen.coordinator.Coordinator
  := do
  let listed ← keygen.coordinator.lists.Coordinator.under_list self header
  let a ← Array.index_usize self.dealt.items header.from
  let v ← Array.index_usize a item.to
  let i := alloc.vec.Vec.len v
  let (keep, take) ←
    keygen.coordinator.lists.Coordinator.keep_item_loop header item
      { start := 0#usize, «end» := i } self.ids self.pi self.key self.secret
      self.coordinators self.stage self.paused self.asked self.sent
      self.sent_whole self.replies self.shown self.shown_version self.marks_due
      self.took_over self.marks self.named self.open self.whole self.misses
      self.fails self.level self.best self.moved self.idle self.lambda
      self.dealt.hellos self.dealt.hello_due self.dealt.version
      self.dealt.served self.dealt.headers self.dealt.items self.dealt.fresh
      self.dealt.unseen self.dealt.open self.chosen self.circuit self.ending
      self.rounds self.refusals self.stamps self.counts header.from header.draw
      header.table header.hashes header.sig listed (alloc.vec.Vec.new
      (keygen.seeds.Header × keygen.seeds.Item)) true
  if take
  then
    let h ← keygen.seeds.Header.Insts.CoreCloneClone.clone header
    let i1 ← keygen.seeds.Item.Insts.CoreCloneClone.clone item
    let keep1 ← alloc.vec.Vec.push keep (h, i1)
    let _ ← Array.index_usize self.dealt.items header.from
    massert (item.to < 4#usize)
    let (a1, index_mut_back) ←
      Array.index_mut_usize self.dealt.items header.from
    let (v1, index_mut_back1) ← Array.index_mut_usize a1 item.to
    let a2 := index_mut_back1 v1
    let a3 := index_mut_back a2
    let (a4, index_mut_back2) ← Array.index_mut_usize a3 header.from
    let a5 ← Array.update a4 item.to keep1
    let a6 ← Array.update self.dealt.fresh item.to true
    let (a7, index_mut_back3) ← Array.index_mut_usize self.dealt.unseen item.to
    let a8 ← Array.update a7 header.from true
    let a9 := index_mut_back2 a5
    let a10 := index_mut_back3 a8
    let b ←
      keygen.coordinator.lists.Coordinator.still_missing
        {
          self
            with
            dealt :=
              { self.dealt with items := a9, fresh := a6, unseen := a10 }
        } item.to
    let a11 ← Array.update self.chosen.missing item.to b
    ok
      {
        self
          with
          dealt := { self.dealt with items := a9, fresh := a6, unseen := a10 },
          chosen := { self.chosen with missing := a11 }
      }
  else ok self

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::item_fits]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.item_fits
  (self : keygen.coordinator.Coordinator) (header : keygen.seeds.Header)
  (item : keygen.seeds.Item) :
  Result Bool
  := do
  let a ← keygen.seeds.Item.digest item
  let b ← keygen.seeds.Header.names header a
  if b
  then
    let b1 ←
      keygen.coordinator.lists.Coordinator.under_hello self header.from item
    if b1
    then
      let i := alloc.vec.Vec.len item.masked
      let i1 ← keygen.seeds.DEAL_BODY
      ok (i = i1)
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_deal]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_deal_loop0.body
  (i : Std.Usize) (i1 : Std.U8) (a : Array (Array Std.U8 64#usize) 4#usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec keygen.seeds.Item)
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let item ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Item) v2 k
    let b ←
      keygen.coordinator.lists.Coordinator.item_fits self
        { «from» := i, draw := i1, table := a, hashes := v, sig := v1 } item
    if b
    then
      let self1 ←
        keygen.coordinator.lists.Coordinator.keep_item self
          { «from» := i, draw := i1, table := a, hashes := v, sig := v1 } item
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_deal]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_deal_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) (i1 : Std.U8)
  (a : Array (Array Std.U8 64#usize) 4#usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec keygen.seeds.Item) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.lists.Coordinator.take_deal_loop0.body i i1 a v v1 v2
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_deal]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_deal_loop1.body
  (v : alloc.vec.Vec keygen.seeds.Hello) (a : Array Std.Usize 4#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (d : keygen.coordinator.Dealt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Dealt) keygen.coordinator.Dealt)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Hello) v k
    let i1 ← Array.index_usize a h.from
    let (a1, index_mut_back) ← Array.index_mut_usize d.served i
    let a2 ← Array.update a1 h.from i1
    let a3 := index_mut_back a2
    ok (cont (iter1, { d with served := a3 }))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_deal]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_deal_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec keygen.seeds.Hello) (a : Array Std.Usize 4#usize)
  (d : keygen.coordinator.Dealt) (i : Std.Usize) :
  Result keygen.coordinator.Dealt
  := do
  loop
    (fun (iter1, d1) =>
      keygen.coordinator.lists.Coordinator.take_deal_loop1.body v a i iter1 d1)
    (iter, d)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_deal]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_deal
  (self : keygen.coordinator.Coordinator) (i : Std.Usize)
  (d : keygen.seeds.Dealing) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  if d.header.from != i
  then ok (false, self)
  else
    let b ← keygen.seeds.Header.valid d.header self.ids self.pi
    if b
    then
      let i1 := alloc.vec.Vec.len d.items
      let self1 ←
        keygen.coordinator.lists.Coordinator.take_deal_loop0
          { start := 0#usize, «end» := i1 } self d.header.from d.header.draw
          d.header.table d.header.hashes d.header.sig d.items
      let i2 := alloc.vec.Vec.len self1.shown
      let d1 ←
        keygen.coordinator.lists.Coordinator.take_deal_loop1
          { start := 0#usize, «end» := i2 } self1.shown self1.shown_version
          self1.dealt i
      massert (i < 4#usize)
      let (o, index_mut_back) ← Array.index_mut_usize d1.headers i
      let a := index_mut_back o
      let a1 ← Array.update a i (some d.header)
      ok (true,
        { self1 with moved := true, dealt := { d1 with headers := a1 } })
    else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::forget_hello]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.forget_hello_loop0_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a25 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b4 : Bool)
  (a26 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b5 : Bool)
  (a27 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b6 : Bool) (b7 : Bool)
  (a28 : Array Bool 4#usize) (a29 : Array Bool 4#usize)
  (a30 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a31 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (j : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keep : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item))) (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done keep)
  | some k =>
    let a32 ← Array.index_usize a22 j
    let v6 ← Array.index_usize a32 i1
    let (h, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v6 k
    let b8 ←
      keygen.coordinator.lists.Coordinator.under_list
        {
          ids := a,
          pi := a1,
          key := v,
          secret := v1,
          coordinators := v2,
          stage := s,
          paused := s1,
          asked := a2,
          sent := a3,
          sent_whole := a4,
          replies := a5,
          shown := v3,
          shown_version := a6,
          marks_due := a7,
          took_over := b,
          marks := a8,
          named := a9,
          «open» := a10,
          whole := a11,
          misses := a12,
          fails := a13,
          level := a14,
          best := a15,
          moved := b1,
          idle := b2,
          lambda := a16,
          dealt :=
            {
              hellos := a17,
              hello_due := a18,
              version := a19,
              served := a20,
              headers := a21,
              items := a22,
              fresh := a23,
              unseen := a24,
              «open» := b3
            },
          chosen :=
            {
              list := v4,
              accepts := a25,
              certificate := o,
              shown := b4,
              commits := a26,
              bound := b5,
              endings := a27,
              ended := b6,
              refuted := b7,
              holders := a28,
              missing := a29,
              forwards := a30,
              forwarded := a31
            },
          circuit := c,
          ending := e,
          rounds := i,
          refusals := v5,
          stamps := s2,
          counts := c1
        } h
    if b8
    then
      let a33 ← Array.index_usize a22 j
      let v7 ← Array.index_usize a33 i1
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (keygen.seeds.Header × keygen.seeds.Item)) v7 k
      let p1 ← (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
      let keep1 ← alloc.vec.Vec.push keep p1
      ok (cont (iter1, keep1))
    else ok (cont (iter1, keep))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::forget_hello]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.forget_hello_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a25 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b4 : Bool)
  (a26 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b5 : Bool)
  (a27 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b6 : Bool) (b7 : Bool)
  (a28 : Array Bool 4#usize) (a29 : Array Bool 4#usize)
  (a30 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a31 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (j : Std.Usize) (i1 : Std.Usize)
  (keep : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  := do
  loop
    (fun (iter1, keep1) =>
      keygen.coordinator.lists.Coordinator.forget_hello_loop0_loop0.body a a1 v
      v1 v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16
      a17 a18 a19 a20 a21 a22 a23 a24 b3 v4 a25 o b4 a26 b5 a27 b6 b7 a28 a29
      a30 a31 c e i v5 s2 c1 j i1 iter1 keep1)
    (iter, keep)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::forget_hello]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.forget_hello_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize) (a22 : Array Bool 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a24 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b4 : Bool)
  (a25 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b5 : Bool)
  (a26 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b6 : Bool) (b7 : Bool)
  (a27 : Array Bool 4#usize) (a28 : Array Bool 4#usize)
  (a29 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (c : keygen.coordinator.Circuit) (e : keygen.coordinator.Ending)
  (i : Std.Usize) (v5 : alloc.vec.Vec (Std.Usize × Abort))
  (s2 : keygen.coordinator.Stamps) (c1 : keygen.coordinator.Counts)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a30 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a31 : Array (Array Bool 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) 4#usize) 4#usize)
    × (Array (Array Bool 4#usize) 4#usize)) ((Array (Array (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item)) 4#usize) 4#usize) × (Array
    (Array Bool 4#usize) 4#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (a30, a31))
  | some i1 =>
    let _ ← Array.index_usize a30 i1
    massert (j < 4#usize)
    let (a32, index_mut_back) ← Array.index_mut_usize a30 i1
    let (v6, index_mut_back1) ← Array.index_mut_usize a32 j
    let a33 := index_mut_back1 v6
    let a34 := index_mut_back a33
    let (a35, index_mut_back2) ← Array.index_mut_usize a34 i1
    let a36 ←
      Array.update a35 j (alloc.vec.Vec.new (keygen.seeds.Header ×
        keygen.seeds.Item))
    let (a37, index_mut_back3) ← Array.index_mut_usize a31 i1
    let a38 ← Array.update a37 j false
    let a39 := index_mut_back2 a36
    let a40 ← Array.index_usize a39 j
    let v7 ← Array.index_usize a40 i1
    let i2 := alloc.vec.Vec.len v7
    let a41 := index_mut_back3 a38
    let keep ←
      keygen.coordinator.lists.Coordinator.forget_hello_loop0_loop0
        { start := 0#usize, «end» := i2 } a a1 v v1 v2 s s1 a2 a3 a4 a5 v3 a6
        a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 a17 a18 a19 a20 a21 a39
        a22 a23 b3 v4 a24 o b4 a25 b5 a26 b6 b7 a27 a28 a29 a41 c e i v5 s2 c1
        j i1 (alloc.vec.Vec.new (keygen.seeds.Header × keygen.seeds.Item))
    let _ ← Array.index_usize a39 j
    massert (i1 < 4#usize)
    let (a42, index_mut_back4) ← Array.index_mut_usize a39 j
    let (v8, index_mut_back5) ← Array.index_mut_usize a42 i1
    let a43 := index_mut_back5 v8
    let a44 := index_mut_back4 a43
    let (a45, index_mut_back6) ← Array.index_mut_usize a44 j
    let a46 ← Array.update a45 i1 keep
    let a47 := index_mut_back6 a46
    ok (cont (iter1, a47, a41))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::forget_hello]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.forget_hello_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a25 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b4 : Bool)
  (a26 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b5 : Bool)
  (a27 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b6 : Bool) (b7 : Bool)
  (a28 : Array Bool 4#usize) (a29 : Array Bool 4#usize)
  (a30 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a31 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (j : Std.Usize) :
  Result ((Array (Array (alloc.vec.Vec (keygen.seeds.Header ×
    keygen.seeds.Item)) 4#usize) 4#usize) × (Array (Array Bool 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, a32, a33) =>
      keygen.coordinator.lists.Coordinator.forget_hello_loop0.body a a1 v v1 v2
      s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 a17
      a18 a19 a20 a21 a23 a24 b3 v4 a25 o b4 a26 b5 a27 b6 b7 a28 a29 a30 c e i
      v5 s2 c1 j iter1 a32 a33)
    (iter, a22, a31)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::forget_hello]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.forget_hello
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let self1 ← keygen.coordinator.ending.Coordinator.drop_given self j
  let i ← Array.index_usize self1.dealt.version j
  let i1 ← i + 1#usize
  let a ← Array.update self1.dealt.version j i1
  let (o, index_mut_back) ← Array.index_mut_usize self1.dealt.headers j
  let (_, o1) := core.option.Option.take o
  let a1 := Array.repeat 4#usize 0#usize
  let a2 ← Array.update self1.dealt.served j a1
  massert (j < 4#usize)
  let (v, index_mut_back1) ← Array.index_mut_usize self1.chosen.forwards j
  let a3 := index_mut_back1 v
  let a4 ← Array.update a3 j (alloc.vec.Vec.new keygen.seeds.Forward)
  let a5 ← Array.update self1.chosen.missing j false
  let a6 ← Array.update self1.level j keygen.coordinator.NEW
  let a7 := index_mut_back o1
  let (a8, a9) ←
    keygen.coordinator.lists.Coordinator.forget_hello_loop0
      { start := 0#usize, «end» := params.PARTIES } self1.ids self1.pi
      self1.key self1.secret self1.coordinators self1.stage self1.paused
      self1.asked self1.sent self1.sent_whole self1.replies self1.shown
      self1.shown_version self1.marks_due self1.took_over self1.marks
      self1.named self1.open self1.whole self1.misses self1.fails a6 
      self1.best self1.moved self1.idle self1.lambda self1.dealt.hellos
      self1.dealt.hello_due a a2 a7 self1.dealt.items self1.dealt.fresh
      self1.dealt.unseen self1.dealt.open self1.chosen.list
      self1.chosen.accepts self1.chosen.certificate self1.chosen.shown
      self1.chosen.commits self1.chosen.bound self1.chosen.endings
      self1.chosen.ended self1.chosen.refuted self1.chosen.holders a5 a4
      self1.chosen.forwarded self1.circuit self1.ending self1.rounds
      self1.refusals self1.stamps self1.counts j
  ok
    {
      self1
        with
        level := a6,
        dealt :=
          {
            self1.dealt
              with
              version := a, served := a2, headers := a7, items := a8
          },
        chosen :=
          { self1.chosen with missing := a5, forwards := a4, forwarded := a9 }
    }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_hello]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_hello_loop.body
  (d : keygen.coordinator.Dealt) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (keygen.coordinator.Dealt × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, count))
  | some i =>
    let o1 ← Array.index_usize d.hellos i
    let b := core.option.Option.is_some o1
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_hello]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_hello_loop
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (count : Std.Usize) :
  Result (keygen.coordinator.Dealt × Std.Usize)
  := do
  loop
    (fun (iter1, count1) =>
      keygen.coordinator.lists.Coordinator.take_hello_loop.body d iter1 count1)
    (iter, count)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_hello]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_hello
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (h : keygen.seeds.Hello) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  if h.from != j
  then ok (false, self)
  else
    let b ← keygen.seeds.Hello.valid h self.ids self.pi
    if b
    then
      let o ← Array.index_usize self.dealt.hellos j
      let (newer, same) ←
        match o with
        | none => ok (true, false)
        | some old =>
          do
          let b1 ← keygen.seeds.Hello.Insts.CoreCmpPartialEqHello.eq h old
          ok (decide (h.draw > old.draw), b1)
      let (same1, b1) ←
        if newer
        then ok (same, false)
        else
          do
          let b2 : Bool ←
            if same
            then ok false
            else Array.index_usize self.dealt.hello_due j
          ok (same, b2)
      let (_, index_mut_back) ← Array.index_mut_usize self.dealt.hello_due j
      let (a, a1, v, v1, v2, s, s1, a2, a3, a4, a5, v3, a6, a7, b2, a8, a9,
        a10, a11, a12, a13, a14, a15, b3, b4, a16, d, c, c1, e, i, v4, s2, c2)
        ←
        do
        massert ((¬ newer) || (j < 4#usize))
        if newer
        then
          let (o1, index_mut_back1) ← Array.index_mut_usize self.dealt.hellos j
          let a17 := index_mut_back1 o1
          let a18 ← Array.update a17 j (some h)
          let a19 := index_mut_back b1
          let self1 ←
            keygen.coordinator.lists.Coordinator.forget_hello
              {
                self
                  with
                  dealt := { self.dealt with hellos := a18, hello_due := a19 }
              } j
          ok (self1.ids, self1.pi, self1.key, self1.secret, self1.coordinators,
            self1.stage, self1.paused, self1.asked, self1.sent,
            self1.sent_whole, self1.replies, self1.shown, self1.shown_version,
            self1.marks_due, self1.took_over, self1.marks, self1.named,
            self1.open, self1.whole, self1.misses, self1.fails, self1.level,
            self1.best, true, self1.idle, self1.lambda, self1.dealt,
            self1.chosen, self1.circuit, self1.ending, self1.rounds,
            self1.refusals, self1.stamps, self1.counts)
        else
          let a17 := index_mut_back b1
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            self.replies, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, { self.dealt with hello_due := a17 },
            self.chosen, self.circuit, self.ending, self.rounds, self.refusals,
            self.stamps, self.counts)
      let (d1, count) ←
        keygen.coordinator.lists.Coordinator.take_hello_loop
          { start := 0#usize, «end» := params.PARTIES } d 0#usize
      let b5 : Bool ←
        if d1.open
        then ok true
        else do
             let i1 ← params.PARTIES - keygen.seeds.FAULTS
             ok (count >= i1)
      if newer
      then
        ok (true,
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b2,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b3,
            idle := b4,
            lambda := a16,
            dealt := { d1 with «open» := b5 },
            chosen := c,
            circuit := c1,
            ending := e,
            rounds := i,
            refusals := v4,
            stamps := s2,
            counts := c2
          })
      else
        ok (same1,
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b2,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b3,
            idle := b4,
            lambda := a16,
            dealt := { d1 with «open» := b5 },
            chosen := c,
            circuit := c1,
            ending := e,
            rounds := i,
            refusals := v4,
            stamps := s2,
            counts := c2
          })
    else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::note_signers]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.note_signers_loop.body
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let b ← Array.index_usize self.chosen.holders i
    let b1 : Bool ←
      if b
      then ok true
      else
        do
        let o1 ← Array.index_usize sigs i
        ok (core.option.Option.is_some o1)
    let a ← Array.update self.chosen.holders i b1
    ok (cont (iter1,
      { self with chosen := { self.chosen with holders := a } }))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::note_signers]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.note_signers_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator)
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.lists.Coordinator.note_signers_loop.body sigs iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::note_signers]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.note_signers
  (self : keygen.coordinator.Coordinator)
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result keygen.coordinator.Coordinator
  := do
  keygen.coordinator.lists.Coordinator.note_signers_loop
    { start := 0#usize, «end» := params.PARTIES } self sigs

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::note_holders]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.note_holders
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result keygen.coordinator.Coordinator
  := do
  let a ← Array.update self.chosen.holders j true
  keygen.coordinator.lists.Coordinator.note_signers
    { self with chosen := { self.chosen with holders := a } } sigs

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::finals_shown]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.finals_shown_loop0_loop0.body
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U8)) 4#usize)) (Array (Option (alloc.vec.Vec Std.U8))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ← Array.index_usize sigs i
    let b := core.option.Option.is_some o1
    if b
    then
      let o2 ← Array.index_usize sigs i
      let o3 ←
        core.option.Option.Insts.CoreCloneClone.clone
          (core.clone.CloneallocvecVec core.clone.CloneU8) o2
      massert (i < 4#usize)
      let (o4, index_mut_back) ← Array.index_mut_usize out i
      let out1 := index_mut_back o4
      let a ← Array.update out1 i o3
      ok (cont (iter1, a))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::finals_shown]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.finals_shown_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (sigs : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.lists.Coordinator.finals_shown_loop0_loop0.body sigs
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::finals_shown]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.finals_shown_loop0.body
  (self : keygen.coordinator.Coordinator) (kd : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U8)) 4#usize)) (Array (Option (alloc.vec.Vec Std.U8))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← Array.index_usize self.chosen.endings j
    match o1 with
    | none => ok (cont (iter1, out))
    | some p =>
      let (shown, sigs) := p
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 shown kd
      if b
      then
        let out1 ←
          keygen.coordinator.lists.Coordinator.finals_shown_loop0_loop0
            { start := 0#usize, «end» := params.PARTIES } out sigs
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::finals_shown]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.finals_shown_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (kd : Array Std.U8 64#usize)
  (out : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.lists.Coordinator.finals_shown_loop0.body self kd
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::finals_shown]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.finals_shown
  (self : keygen.coordinator.Coordinator) (kd : Array Std.U8 64#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  := do
  keygen.coordinator.lists.Coordinator.finals_shown_loop0
    { start := 0#usize, «end» := params.PARTIES } self kd
    (Array.make 4#usize [ none, none, none, none ])

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_last]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_last_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (body : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (good : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U8)) 4#usize)) (Array (Option (alloc.vec.Vec Std.U8))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) sigs k
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
    let s1 := alloc.vec.Vec.deref body
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) sigs k
    let s2 := alloc.vec.Vec.deref v
    let b ← keygen.seeds.signed a a1 i s s1 s2
    if b
    then
      let (_, v1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) sigs k
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
      let (i1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) sigs k
      massert (i1 < 4#usize)
      let (o1, index_mut_back) ← Array.index_mut_usize good i1
      let good1 := index_mut_back o1
      let a2 ← Array.update good1 i1 (some v2)
      ok (cont (iter1, a2))
    else ok (cont (iter1, good))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_last]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_last_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (body : alloc.vec.Vec Std.U8)
  (good : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  := do
  loop
    (fun (iter1, good1) =>
      keygen.coordinator.lists.Coordinator.take_last_loop0.body a a1 sigs body
      iter1 good1)
    (iter, good)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_last]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_last_loop1.body
  (finals : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (c : keygen.coordinator.Circuit) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    keygen.coordinator.Circuit) (Bool × keygen.coordinator.Circuit))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b, c))
  | some i =>
    let o1 ← Array.index_usize finals i
    let b1 := core.option.Option.is_some o1
    if b1
    then
      let (c1, b2) ←
        if b
        then ok (c, true)
        else
          do
          let o2 ← Array.index_usize c.finals i
          let b3 := core.option.Option.is_none o2
          ok (c, b3)
      let o2 ← Array.index_usize finals i
      let o3 ←
        core.option.Option.Insts.CoreCloneClone.clone
          (core.clone.CloneallocvecVec core.clone.CloneU8) o2
      massert (i < 4#usize)
      let (o4, index_mut_back) ← Array.index_mut_usize c1.finals i
      let a := index_mut_back o4
      let a1 ← Array.update a i o3
      ok (cont (iter1, b2, { c1 with finals := a1 }))
    else ok (cont (iter1, b, c))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_last]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_last_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (c : keygen.coordinator.Circuit)
  (finals : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (Bool × keygen.coordinator.Circuit)
  := do
  loop
    (fun (iter1, b1, c1) =>
      keygen.coordinator.lists.Coordinator.take_last_loop1.body finals iter1 b1
      c1)
    (iter, b, c)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_last]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_last
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (last : Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
  (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
  Std.U8))))) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  match last with
  | none => ok (true, self)
  | some x =>
    let (list, replies, sigs) := x
    if self.chosen.bound
    then
      let a ← keygen.seeds.list_digest self.pi list
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a
          self.lambda
      if b
      then ok (true, self)
      else
        let s := alloc.vec.Vec.deref replies
        let o ← keygen.ending self.pi self.lambda s
        match o with
        | none => ok (false, self)
        | some x1 =>
          let (kd, body) := x1
          let i := alloc.vec.Vec.len sigs
          let good ←
            keygen.coordinator.lists.Coordinator.take_last_loop0
              { start := 0#usize, «end» := i } self.ids self.pi sigs body
              (Array.make 4#usize [ none, none, none, none ])
          massert (j < 4#usize)
          let (o1, index_mut_back) ←
            Array.index_mut_usize self.chosen.endings j
          let a1 := index_mut_back o1
          let a2 ← Array.update a1 j (some (kd, good))
          let finals ←
            keygen.coordinator.lists.Coordinator.finals_shown
              { self with chosen := { self.chosen with endings := a2 } } kd
          let i1 ← keygen.coordinator.signers finals
          if i1 > keygen.seeds.FAULTS
          then
            let v ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U32)) replies 0#usize
            let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
            let v2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U32)) replies 1#usize
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v2
            let v4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U32)) replies 2#usize
            let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v4
            let v6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U32)) replies 3#usize
            let v7 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v6
            let a3 := Array.repeat 2#usize true
            let self1 ←
              keygen.coordinator.lists.Coordinator.note_holders
                {
                  self
                    with
                    chosen := { self.chosen with endings := a2 },
                    circuit :=
                      {
                        self.circuit
                          with
                          opened := (Array.make 2#usize [ v1, v3 ]),
                          stands := a3,
                          o3 := v5,
                          tee := v7
                      }
                } j finals
            let i2 ← keygen.coordinator.signers finals
            let i3 ← keygen.seeds.QUORUM
            let (b1, c) ←
              keygen.coordinator.lists.Coordinator.take_last_loop1
                { start := 0#usize, «end» := params.PARTIES } self1.moved
                self1.circuit finals
            ok (true,
              {
                self1
                  with
                  moved := b1,
                  chosen := { self1.chosen with ended := (i2 >= i3) },
                  circuit := c
              })
          else
            ok (true,
              { self with chosen := { self.chosen with endings := a2 } })
    else ok (true, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::thin_items]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.thin_items_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (i1 : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (top : Option (Std.Usize × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Std.Usize ×
    Std.U8))) (Option (Std.Usize × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some k =>
    let a25 ← Array.index_usize a22 i1
    let v5 ← Array.index_usize a25 j
    let (header, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v5 k
    let (top1, header1, higher) ←
      match top with
      | none => ok (none, header, true)
      | some p => let (_, draw) := p
                  ok (top, header, decide (header.draw >= draw))
    if higher
    then
      let b4 ←
        keygen.coordinator.lists.Coordinator.under_list
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt :=
              {
                hellos := a17,
                hello_due := a18,
                version := a19,
                served := a20,
                headers := a21,
                items := a22,
                fresh := a23,
                unseen := a24,
                «open» := b3
              },
            chosen := c,
            circuit := c1,
            ending := e,
            rounds := i,
            refusals := v4,
            stamps := s2,
            counts := c2
          } header1
      if b4
      then ok (cont (iter1, top1))
      else ok (cont (iter1, some (k, header1.draw)))
    else ok (cont (iter1, top1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::thin_items]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.thin_items_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (i1 : Std.Usize) (j : Std.Usize)
  (top : Option (Std.Usize × Std.U8)) :
  Result (Option (Std.Usize × Std.U8))
  := do
  loop
    (fun (iter1, top1) =>
      keygen.coordinator.lists.Coordinator.thin_items_loop0.body a a1 v v1 v2 s
      s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 a17 a18
      a19 a20 a21 a22 a23 a24 b3 c c1 e i v4 s2 c2 i1 j iter1 top1)
    (iter, top)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::thin_items]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.thin_items_loop1.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (i1 : Std.Usize) (j : Std.Usize)
  (top : Option (Std.Usize × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (keep : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item))) (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keep)
  | some k =>
    let a25 ← Array.index_usize a22 i1
    let v5 ← Array.index_usize a25 j
    let (header, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v5 k
    let b4 ←
      keygen.coordinator.lists.Coordinator.under_list
        {
          ids := a,
          pi := a1,
          key := v,
          secret := v1,
          coordinators := v2,
          stage := s,
          paused := s1,
          asked := a2,
          sent := a3,
          sent_whole := a4,
          replies := a5,
          shown := v3,
          shown_version := a6,
          marks_due := a7,
          took_over := b,
          marks := a8,
          named := a9,
          «open» := a10,
          whole := a11,
          misses := a12,
          fails := a13,
          level := a14,
          best := a15,
          moved := b1,
          idle := b2,
          lambda := a16,
          dealt :=
            {
              hellos := a17,
              hello_due := a18,
              version := a19,
              served := a20,
              headers := a21,
              items := a22,
              fresh := a23,
              unseen := a24,
              «open» := b3
            },
          chosen := c,
          circuit := c1,
          ending := e,
          rounds := i,
          refusals := v4,
          stamps := s2,
          counts := c2
        } header
    if b4
    then
      let a26 ← Array.index_usize a22 i1
      let v6 ← Array.index_usize a26 j
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (keygen.seeds.Header × keygen.seeds.Item)) v6 k
      let p1 ← (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
      let keep1 ← alloc.vec.Vec.push keep p1
      ok (cont (iter1, keep1))
    else
      let b5 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize
          core.cmp.PartialEqU8) top (some (k, header.draw))
      if b5
      then
        let a26 ← Array.index_usize a22 i1
        let v6 ← Array.index_usize a26 j
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (keygen.seeds.Header × keygen.seeds.Item)) v6 k
        let p1 ←
          (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
        let keep1 ← alloc.vec.Vec.push keep p1
        ok (cont (iter1, keep1))
      else ok (cont (iter1, keep))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::thin_items]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.thin_items_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (i1 : Std.Usize) (j : Std.Usize)
  (top : Option (Std.Usize × Std.U8))
  (keep : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  := do
  loop
    (fun (iter1, keep1) =>
      keygen.coordinator.lists.Coordinator.thin_items_loop1.body a a1 v v1 v2 s
      s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 a17 a18
      a19 a20 a21 a22 a23 a24 b3 c c1 e i v4 s2 c2 i1 j top iter1 keep1)
    (iter, keep)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::thin_items]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.thin_items
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) (j : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  let a ← Array.index_usize self.dealt.items i
  let v ← Array.index_usize a j
  let i1 := alloc.vec.Vec.len v
  let top ←
    keygen.coordinator.lists.Coordinator.thin_items_loop0
      { start := 0#usize, «end» := i1 } self.ids self.pi self.key self.secret
      self.coordinators self.stage self.paused self.asked self.sent
      self.sent_whole self.replies self.shown self.shown_version self.marks_due
      self.took_over self.marks self.named self.open self.whole self.misses
      self.fails self.level self.best self.moved self.idle self.lambda
      self.dealt.hellos self.dealt.hello_due self.dealt.version
      self.dealt.served self.dealt.headers self.dealt.items self.dealt.fresh
      self.dealt.unseen self.dealt.open self.chosen self.circuit self.ending
      self.rounds self.refusals self.stamps self.counts i j none
  let a1 ← Array.index_usize self.dealt.items i
  let v1 ← Array.index_usize a1 j
  let i2 := alloc.vec.Vec.len v1
  let keep ←
    keygen.coordinator.lists.Coordinator.thin_items_loop1
      { start := 0#usize, «end» := i2 } self.ids self.pi self.key self.secret
      self.coordinators self.stage self.paused self.asked self.sent
      self.sent_whole self.replies self.shown self.shown_version self.marks_due
      self.took_over self.marks self.named self.open self.whole self.misses
      self.fails self.level self.best self.moved self.idle self.lambda
      self.dealt.hellos self.dealt.hello_due self.dealt.version
      self.dealt.served self.dealt.headers self.dealt.items self.dealt.fresh
      self.dealt.unseen self.dealt.open self.chosen self.circuit self.ending
      self.rounds self.refusals self.stamps self.counts i j top
      (alloc.vec.Vec.new (keygen.seeds.Header × keygen.seeds.Item))
  let _ ← Array.index_usize self.dealt.items i
  massert (j < 4#usize)
  let (a2, index_mut_back) ← Array.index_mut_usize self.dealt.items i
  let (v2, index_mut_back1) ← Array.index_mut_usize a2 j
  let a3 := index_mut_back1 v2
  let a4 := index_mut_back a3
  let (a5, index_mut_back2) ← Array.index_mut_usize a4 i
  let a6 ← Array.update a5 j keep
  let a7 := index_mut_back2 a6
  ok { self with dealt := { self.dealt with items := a7 } }

/-- [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Circuit}::default]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Circuit.Insts.CoreDefaultDefault.default
  : Result keygen.coordinator.Circuit := do
  let a ←
    core.default.DefaultArray.default 2#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault engine.Window)
  let a1 ←
    core.default.DefaultArray.default 2#usize (core.default.DefaultArray
      4#usize (core.option.Option.Insts.CoreDefaultDefault (alloc.vec.Vec
      (alloc.vec.Vec Std.U32))))
  let a2 ←
    core.default.DefaultArray.default 2#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
  let a3 ←
    core.default.DefaultArray.default 2#usize Bool.Insts.CoreDefaultDefault
  let b ← core.default.DefaultBool.default
  let b1 ← core.default.DefaultBool.default
  let c ← keygen.coordinator.Check.Insts.CoreDefaultDefault.default
  let a4 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault ((alloc.vec.Vec Std.U32) ×
      (Array (Array Std.U8 32#usize) 4#usize)))
  let a5 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault ((alloc.vec.Vec Std.U32) ×
      (Array (Array Std.U8 32#usize) 4#usize)))
  let a6 ←
    core.default.DefaultArray.default 2#usize (core.default.DefaultArray
      4#usize Bool.Insts.CoreDefaultDefault)
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let a7 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault (alloc.vec.Vec Std.U8))
  ok
    {
      windows := a,
      points := a1,
      opened := a2,
      stands := a3,
      trusted := b,
      bare := b1,
      check := c,
      cubes := a4,
      tees := a5,
      on_line := a6,
      o3 := v,
      tee := v1,
      finals := a7
    }

/-- [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Chosen}::default]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Chosen.Insts.CoreDefaultDefault.default
  : Result keygen.coordinator.Chosen := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default keygen.seeds.Header
  let a ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault (alloc.vec.Vec Std.U8))
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default
      keygen.seeds.Certificate
  let b ← core.default.DefaultBool.default
  let a1 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault (alloc.vec.Vec Std.U8))
  let b1 ← core.default.DefaultBool.default
  let a2 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault ((Array Std.U8 64#usize) ×
      (Array (Option (alloc.vec.Vec Std.U8)) 4#usize)))
  let b2 ← core.default.DefaultBool.default
  let b3 ← core.default.DefaultBool.default
  let a3 ←
    core.default.DefaultArray.default 4#usize Bool.Insts.CoreDefaultDefault
  let a4 ←
    core.default.DefaultArray.default 4#usize Bool.Insts.CoreDefaultDefault
  let a5 ←
    core.default.DefaultArray.default 4#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault keygen.seeds.Forward)
  let a6 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize Bool.Insts.CoreDefaultDefault)
  ok
    {
      list := v,
      accepts := a,
      certificate := o,
      shown := b,
      commits := a1,
      bound := b1,
      endings := a2,
      ended := b2,
      refuted := b3,
      holders := a3,
      missing := a4,
      forwards := a5,
      forwarded := a6
    }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::drop_list]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.drop_list
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let a := Array.repeat 64#usize 0#u8
  let c ← keygen.coordinator.Chosen.Insts.CoreDefaultDefault.default
  let c1 ← keygen.coordinator.Circuit.Insts.CoreDefaultDefault.default
  let a1 := Array.repeat 16#usize 0#usize
  let a2 := Array.repeat 4#usize a1
  let a3 := Array.repeat 16#usize false
  let a4 := Array.repeat 4#usize a3
  keygen.coordinator.Coordinator.cap_levels
    {
      self
        with
        «open» := a4, fails := a2, lambda := a, chosen := c, circuit := c1
    } keygen.coordinator.NEW

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::set_list]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.set_list_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let self1 ← keygen.coordinator.lists.Coordinator.thin_items self i j
    ok (cont (iter1, self1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::set_list]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.set_list_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.lists.Coordinator.set_list_loop0_loop0.body i iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::set_list]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.set_list_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ←
      keygen.coordinator.lists.Coordinator.set_list_loop0_loop0
        { start := 0#usize, «end» := params.PARTIES } self i
    ok (cont (iter1, self1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::set_list]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.set_list_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.lists.Coordinator.set_list_loop0.body iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::set_list]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.set_list
  (self : keygen.coordinator.Coordinator)
  (list : alloc.vec.Vec keygen.seeds.Header) :
  Result keygen.coordinator.Coordinator
  := do
  let lambda ← keygen.seeds.list_digest self.pi list
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 lambda
      self.lambda
  if b
  then ok self
  else
    let self1 ← keygen.coordinator.lists.Coordinator.drop_list self
    let i ← self1.counts.lists + 1#usize
    keygen.coordinator.lists.Coordinator.set_list_loop0
      { start := 0#usize, «end» := params.PARTIES }
      {
        self1
          with
          moved := true,
          lambda,
          chosen := { self1.chosen with list },
          counts := { self1.counts with lists := i }
      }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::marks_on]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.marks_on_loop.body
  (self : keygen.coordinator.Coordinator) (lambda : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let o1 ← Array.index_usize self.marks j
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) o1
        (some lambda)
    if b
    then
      let b1 ← Array.index_usize self.named j
      if b1
      then ok (cont (iter1, count))
      else let count1 ← count + 1#usize
           ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::marks_on]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.marks_on_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (lambda : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) =>
      keygen.coordinator.lists.Coordinator.marks_on_loop.body self lambda iter1
      count1)
    (iter, count)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::marks_on]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.marks_on
  (self : keygen.coordinator.Coordinator) (lambda : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  keygen.coordinator.lists.Coordinator.marks_on_loop
    { start := 0#usize, «end» := params.PARTIES } self lambda 0#usize

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::shown_signatures]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.shown_signatures_loop.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (kind : Slice Std.U8) (lambda : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U8)) 4#usize)) (Array (Option (alloc.vec.Vec Std.U8))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) sigs k
    let s ← lift (Array.to_slice lambda)
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) sigs k
    let s1 := alloc.vec.Vec.deref v
    let b ← keygen.seeds.signed a a1 i kind s s1
    if b
    then
      let (_, v1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) sigs k
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
      let (i1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) sigs k
      massert (i1 < 4#usize)
      let (o1, index_mut_back) ← Array.index_mut_usize out i1
      let out1 := index_mut_back o1
      let a2 ← Array.update out1 i1 (some v2)
      ok (cont (iter1, a2))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::shown_signatures]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.shown_signatures_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (kind : Slice Std.U8) (out : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (lambda : Array Std.U8 64#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.lists.Coordinator.shown_signatures_loop.body a a1 sigs
      kind lambda iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::shown_signatures]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.shown_signatures
  (self : keygen.coordinator.Coordinator)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (kind : Slice Std.U8) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  := do
  let b ← keygen.seeds.list_valid self.ids self.pi list
  if b
  then
    let lambda ← keygen.seeds.list_digest self.pi list
    let i := alloc.vec.Vec.len sigs
    keygen.coordinator.lists.Coordinator.shown_signatures_loop
      { start := 0#usize, «end» := i } self.ids self.pi sigs kind
      (Array.make 4#usize [ none, none, none, none ]) lambda
  else ok (Array.make 4#usize [ none, none, none, none ])

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_mark]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_mark
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (certificate : keygen.seeds.Certificate) :
  Result keygen.coordinator.Coordinator
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 97#u8, 99#u8, 99#u8, 101#u8, 112#u8, 116#u8 ]))
  let good ←
    keygen.coordinator.lists.Coordinator.shown_signatures self list
      certificate.accepts s
  let lambda ← keygen.seeds.list_digest self.pi list
  if self.took_over
  then
    let o ← Array.index_usize self.marks j
    let b := core.option.Option.is_some o
    if b
    then
      let o1 ← Array.index_usize self.marks j
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) o1
          (some lambda)
      if b1
      then ok self
      else
        let a ← Array.update self.marks j (some lambda)
        let count ←
          keygen.coordinator.lists.Coordinator.marks_on
            { self with marks := a } lambda
        let i ←
          keygen.coordinator.lists.Coordinator.marks_on
            { self with marks := a } self.lambda
        let (c, wins) ←
          if count > i
          then
            do
            let (b2, b3) ←
              if self.chosen.shown
              then
                do
                let i1 ← keygen.seeds.COMMITS
                let i2 ← params.PARTIES - i1
                ok (true, decide (count > i2))
              else ok (false, true)
            ok ({ self.chosen with shown := b2 }, b3)
          else ok (self.chosen, false)
        let (b2, kept) ←
          if c.bound
          then ok (true, true)
          else
            do
            let i1 ← keygen.coordinator.signers c.commits
            let i2 ← keygen.seeds.COMMITS
            ok (false, decide (i1 >= i2))
        let b3 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 lambda
            self.lambda
        if b3
        then
          if kept
          then ok { self with marks := a, chosen := { c with bound := b2 } }
          else
            if wins
            then
              let self1 ←
                keygen.coordinator.lists.Coordinator.set_list
                  { self with marks := a, chosen := { c with bound := b2 } }
                  list
              let self2 ←
                keygen.coordinator.lists.Coordinator.note_holders self1 j good
              let b4 := core.option.Option.is_none self2.chosen.certificate
              if b4
              then
                ok
                  {
                    self2
                      with
                      chosen :=
                        { self2.chosen with certificate := (some certificate) }
                  }
              else ok self2
            else ok { self with marks := a, chosen := { c with bound := b2 } }
        else
          let self1 ←
            keygen.coordinator.lists.Coordinator.set_list
              { self with marks := a, chosen := { c with bound := b2 } } list
          let self2 ←
            keygen.coordinator.lists.Coordinator.note_holders self1 j good
          let b4 := core.option.Option.is_none self2.chosen.certificate
          if b4
          then
            ok
              {
                self2
                  with
                  chosen :=
                    { self2.chosen with certificate := (some certificate) }
              }
          else ok self2
    else
      let a ← Array.update self.marks j (some lambda)
      let count ←
        keygen.coordinator.lists.Coordinator.marks_on { self with marks := a }
          lambda
      let i ←
        keygen.coordinator.lists.Coordinator.marks_on { self with marks := a }
          self.lambda
      let (c, wins) ←
        if count > i
        then
          do
          let (b1, b2) ←
            if self.chosen.shown
            then
              do
              let i1 ← keygen.seeds.COMMITS
              let i2 ← params.PARTIES - i1
              ok (true, decide (count > i2))
            else ok (false, true)
          ok ({ self.chosen with shown := b1 }, b2)
        else ok (self.chosen, false)
      let (b1, kept) ←
        if c.bound
        then ok (true, true)
        else
          do
          let i1 ← keygen.coordinator.signers c.commits
          let i2 ← keygen.seeds.COMMITS
          ok (false, decide (i1 >= i2))
      let b2 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 lambda
          self.lambda
      if b2
      then
        if kept
        then ok { self with marks := a, chosen := { c with bound := b1 } }
        else
          if wins
          then
            let self1 ←
              keygen.coordinator.lists.Coordinator.set_list
                { self with marks := a, chosen := { c with bound := b1 } } list
            let self2 ←
              keygen.coordinator.lists.Coordinator.note_holders self1 j good
            let b3 := core.option.Option.is_none self2.chosen.certificate
            if b3
            then
              ok
                {
                  self2
                    with
                    chosen :=
                      { self2.chosen with certificate := (some certificate) }
                }
            else ok self2
          else ok { self with marks := a, chosen := { c with bound := b1 } }
      else
        let self1 ←
          keygen.coordinator.lists.Coordinator.set_list
            { self with marks := a, chosen := { c with bound := b1 } } list
        let self2 ←
          keygen.coordinator.lists.Coordinator.note_holders self1 j good
        let b3 := core.option.Option.is_none self2.chosen.certificate
        if b3
        then
          ok
            {
              self2
                with
                chosen :=
                  { self2.chosen with certificate := (some certificate) }
            }
        else ok self2
  else ok self

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_commits]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_commits
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result keygen.coordinator.Coordinator
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
  let good ←
    keygen.coordinator.lists.Coordinator.shown_signatures self list sigs s
  if self.chosen.bound
  then
    let a ← keygen.seeds.list_digest self.pi list
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a self.lambda
    if b
    then ok self
    else
      let self1 ← keygen.coordinator.lists.Coordinator.set_list self list
      let self2 ←
        keygen.coordinator.lists.Coordinator.note_holders self1 j good
      ok
        {
          self2
            with
            chosen := { self2.chosen with commits := good, bound := true }
        }
  else
    let self1 ← keygen.coordinator.lists.Coordinator.set_list self list
    let self2 ← keygen.coordinator.lists.Coordinator.note_holders self1 j good
    ok
      {
        self2
          with
          chosen := { self2.chosen with commits := good, bound := true }
      }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::certified]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.certified
  (self : keygen.coordinator.Coordinator)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (certificate : keygen.seeds.Certificate) :
  Result Bool
  := do
  let lambda ← keygen.seeds.list_digest self.pi list
  let b ← keygen.seeds.list_valid self.ids self.pi list
  if b
  then
    let s := alloc.vec.Vec.deref self.coordinators
    keygen.seeds.Certificate.valid certificate self.ids self.pi s lambda
  else ok false

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::shows]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.shows
  (self : keygen.coordinator.Coordinator)
  (shown : Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
  (Std.Usize × (alloc.vec.Vec Std.U8))))) (kind : Slice Std.U8)
  (count : Std.Usize) :
  Result Bool
  := do
  match shown with
  | none => ok true
  | some p =>
    let (list, sigs) := p
    let a ←
      keygen.coordinator.lists.Coordinator.shown_signatures self list sigs kind
    let i ← keygen.coordinator.signers a
    ok (i >= count)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::take_marks]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.take_marks
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (mark : Option ((alloc.vec.Vec keygen.seeds.Header) ×
  keygen.seeds.Certificate))
  (commits : Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
  (Std.Usize × (alloc.vec.Vec Std.U8))))) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
  let i ← keygen.seeds.COMMITS
  let b ← keygen.coordinator.lists.Coordinator.shows self commits s i
  if b
  then
    let due ← Array.index_usize self.marks_due j
    let (_, index_mut_back) ← Array.index_mut_usize self.marks_due j
    let self1 ←
      match commits with
      | none => let a := index_mut_back false
                ok { self with marks_due := a }
      | some p =>
        let (list, sigs) := p
        let a := index_mut_back false
        keygen.coordinator.lists.Coordinator.take_commits
          { self with marks_due := a } j list sigs
    let self2 ←
      match mark with
      | none => ok self1
      | some p =>
        do
        let (list, certificate) := p
        let b1 ←
          keygen.coordinator.lists.Coordinator.certified self1 list certificate
        if b1
        then
          keygen.coordinator.lists.Coordinator.take_mark self1 j list
            certificate
        else ok self1
    if due
    then ok (true, self2)
    else
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.lambda
          self2.lambda
      ok (b1, self2)
  else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.weigh
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask) (reply : Option keygen.wire.Reply) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  match reply with
  | none => ok (false, self)
  | some r =>
    match r with
    | keygen.wire.Reply.Hello h =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello =>
        keygen.coordinator.lists.Coordinator.take_hello self j h
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Deal d =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal =>
        keygen.coordinator.lists.Coordinator.take_deal self j d
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Accept sig points =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List «with» =>
        keygen.coordinator.lists.Coordinator.take_accept self j «with» sig
          points
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Complaint c =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ =>
        keygen.coordinator.lists.Coordinator.take_complaint self j c
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair =>
        keygen.coordinator.lists.Coordinator.take_complaint self j c
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Missing _ =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ =>
        keygen.coordinator.lists.Coordinator.take_missing self j
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair =>
        keygen.coordinator.lists.Coordinator.take_missing self j
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Forward f =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward «to» =>
        keygen.coordinator.lists.Coordinator.take_forward self j «to» f
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Commit sig points =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit «with» =>
        keygen.coordinator.circuit.Coordinator.take_commit self j «with» sig
          points
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Proof proof tags1 =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove =>
        keygen.coordinator.circuit.Coordinator.take_proof self j proof tags1
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Complain provers =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends =>
        let s := alloc.vec.Vec.deref provers
        keygen.coordinator.circuit.Coordinator.take_complain self j s
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.ProofSig sig =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign =>
        keygen.coordinator.circuit.Coordinator.take_signature self j sig
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Ends ends tags1 =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends =>
        keygen.coordinator.circuit.Coordinator.take_ends self j ends tags1
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Vector values tags1 =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes =>
        keygen.coordinator.circuit.Coordinator.take_vector self j 0#usize
          values tags1
      | keygen.coordinator.Ask.Key =>
        keygen.coordinator.circuit.Coordinator.take_vector self j 1#usize
          values tags1
      | keygen.coordinator.Ask.Final => ok (false, self)
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair => ok (false, self)
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Final sig given =>
      match ask with
      | keygen.coordinator.Ask.Marks => ok (false, self)
      | keygen.coordinator.Ask.Hello => ok (false, self)
      | keygen.coordinator.Ask.Deal => ok (false, self)
      | keygen.coordinator.Ask.List _ => ok (false, self)
      | keygen.coordinator.Ask.Forward _ => ok (false, self)
      | keygen.coordinator.Ask.Commit _ => ok (false, self)
      | keygen.coordinator.Ask.Prove => ok (false, self)
      | keygen.coordinator.Ask.Ends => ok (false, self)
      | keygen.coordinator.Ask.Sign => ok (false, self)
      | keygen.coordinator.Ask.Cubes => ok (false, self)
      | keygen.coordinator.Ask.Key => ok (false, self)
      | keygen.coordinator.Ask.Final =>
        keygen.coordinator.circuit.Coordinator.take_final self j sig given
          false
      | keygen.coordinator.Ask.Tags _ _ => ok (false, self)
      | keygen.coordinator.Ask.Repair =>
        keygen.coordinator.circuit.Coordinator.take_final self j sig given true
      | keygen.coordinator.Ask.Pair => ok (false, self)
    | keygen.wire.Reply.Given _ => ok (false, self)
    | keygen.wire.Reply.Marks mark commits last =>
      let (taken, self1) ←
        keygen.coordinator.lists.Coordinator.take_marks self j mark commits
      let before ← keygen.coordinator.signers self1.circuit.finals
      let (b, self2) ←
        keygen.coordinator.lists.Coordinator.take_last self1 j last
      if b
      then
        if taken
        then ok (true, self2)
        else
          let i ← keygen.coordinator.signers self2.circuit.finals
          ok (decide (i > before), self2)
      else ok (false, self2)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::owes_deal]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.owes_deal_loop.body
  (self : keygen.coordinator.Coordinator) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (owes : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, owes))
  | some j =>
    let o1 ← Array.index_usize self.dealt.hellos j
    let b := core.option.Option.is_some o1
    let kept : Bool ←
      if b
      then do
           let b1 ← Array.index_usize self.named j
           ok (¬ b1)
      else ok false
    if owes
    then ok (cont (iter1, true))
    else
      if j != i
      then
        if kept
        then
          let a ← Array.index_usize self.dealt.served i
          let i1 ← Array.index_usize a j
          let i2 ← Array.index_usize self.dealt.version j
          ok (cont (iter1, i1 != i2))
        else ok (cont (iter1, false))
      else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::owes_deal]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.owes_deal_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) (owes : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, owes1) =>
      keygen.coordinator.lists.Coordinator.owes_deal_loop.body self i iter1
      owes1)
    (iter, owes)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::owes_deal]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.owes_deal
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) : Result Bool := do
  let (self1, owes) ←
    keygen.coordinator.lists.Coordinator.owes_deal_loop
      { start := 0#usize, «end» := params.PARTIES } self i false
  if owes
  then
    if self1.dealt.open
    then
      let o ← Array.index_usize self1.dealt.hellos i
      ok (core.option.Option.is_some o)
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_hello]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_hello_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (passed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator × Bool) (keygen.coordinator.Coordinator ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, passed))
  | some j =>
    let (o1, index_mut_back) ← Array.index_mut_usize self.replies j
    let (reply, o2) := core.option.Option.take o1
    let a := index_mut_back o2
    let (taken, self1) ←
      keygen.coordinator.Coordinator.weigh { self with replies := a } j
        keygen.coordinator.Ask.Hello reply
    if passed
    then ok (cont (iter1, self1, true))
    else
      if taken
      then
        let passed1 ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            core.cmp.PartialEqUsize self1.ending.repairing o
        ok (cont (iter1, self1, passed1))
      else ok (cont (iter1, self1, false))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_hello]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_hello_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (passed : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, self1, passed1) =>
      keygen.coordinator.ending.Coordinator.after_repair_hello_loop0.body iter1
      self1 passed1)
    (iter, self, passed)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_hello]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_hello_loop1.body
  (self : keygen.coordinator.Coordinator)
  (iter : core.ops.range.Range Std.Usize) (owed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, owed))
  | some i =>
    if owed
    then ok (cont (iter1, true))
    else
      let b ← Array.index_usize self.named i
      if b
      then ok (cont (iter1, false))
      else
        let owed1 ← keygen.coordinator.lists.Coordinator.owes_deal self i
        ok (cont (iter1, owed1))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_hello]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_hello_loop1
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (owed : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, owed1) =>
      keygen.coordinator.ending.Coordinator.after_repair_hello_loop1.body self
      iter1 owed1)
    (iter, owed)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_hello]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_hello
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let (self1, passed) ←
    keygen.coordinator.ending.Coordinator.after_repair_hello_loop0
      { start := 0#usize, «end» := params.PARTIES } self false
  if passed
  then
    let (self2, owed) ←
      keygen.coordinator.ending.Coordinator.after_repair_hello_loop1
        { start := 0#usize, «end» := params.PARTIES } self1 false
    if owed
    then ok { self2 with stage := keygen.coordinator.Stage.RepairDeal }
    else ok { self2 with stage := keygen.coordinator.Stage.RepairOpen }
  else keygen.coordinator.ending.Coordinator.end_repair self1

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_items]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_items_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let asked ← Array.index_usize self.asked j
    match asked with
    | none => ok (cont (iter1, self))
    | some ask =>
      let (o1, index_mut_back) ← Array.index_mut_usize self.replies j
      let (reply, o2) := core.option.Option.take o1
      let a := index_mut_back o2
      let (_, self1) ←
        keygen.coordinator.Coordinator.weigh { self with replies := a } j ask
          reply
      ok (cont (iter1, self1))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_items]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_items_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.ending.Coordinator.after_repair_items_loop.body iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair_items]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair_items
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let self1 ←
    keygen.coordinator.ending.Coordinator.after_repair_items_loop
      { start := 0#usize, «end» := params.PARTIES } self
  ok { self1 with stage := keygen.coordinator.Stage.RepairOpen }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::owes_forward]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.owes_forward
  (self : keygen.coordinator.Coordinator) (h : Std.Usize) («to» : Std.Usize) :
  Result Bool
  := do
  let a ← Array.index_usize self.dealt.served h
  let i ← Array.index_usize a «to»
  let i1 ← Array.index_usize self.dealt.version «to»
  let unserved : Bool ←
    if i = i1
    then
      do
      let a1 ← Array.index_usize self.dealt.items h
      let v ← Array.index_usize a1 «to»
      alloc.vec.Vec.is_empty Global v
    else ok false
  if h != «to»
  then
    if unserved
    then ok false
    else
      let b ← Array.index_usize self.chosen.holders h
      if b
      then
        let b1 ← Array.index_usize self.named «to»
        if b1
        then ok false
        else
          let o ← Array.index_usize self.dealt.hellos «to»
          let b2 := core.option.Option.is_some o
          if b2
          then
            let a1 ← Array.index_usize self.chosen.forwarded h
            let b3 ← Array.index_usize a1 «to»
            ok (¬ b3)
          else ok false
      else ok false
  else ok false

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::repair_forward_ask]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.repair_forward_ask
  (self : keygen.coordinator.Coordinator) (h : Std.Usize) :
  Result (Option keygen.coordinator.Ask)
  := do
  match self.ending.repairing with
  | none => ok none
  | some l =>
    let b ← keygen.coordinator.lists.Coordinator.owes_forward self h l
    if b
    then ok (some (keygen.coordinator.Ask.Forward l))
    else ok none

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::deals_for]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.deals_for_loop0_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (j : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (deals : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item))) (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done deals)
  | some k =>
    let b4 ← Array.index_usize a9 i1
    let goes : Bool ←
      if b4
      then
        do
        let a25 ← Array.index_usize a22 i1
        let v5 ← Array.index_usize a25 j
        let (h, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (keygen.seeds.Header × keygen.seeds.Item)) v5 k
        keygen.coordinator.lists.Coordinator.under_list
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt :=
              {
                hellos := a17,
                hello_due := a18,
                version := a19,
                served := a20,
                headers := a21,
                items := a22,
                fresh := a23,
                unseen := a24,
                «open» := b3
              },
            chosen := c,
            circuit := c1,
            ending := e,
            rounds := i,
            refusals := v4,
            stamps := s2,
            counts := c2
          } h
      else ok true
    if goes
    then
      let i2 := alloc.vec.Vec.len deals
      let i3 ← keygen.wire.DEALS_CAP
      if i2 < i3
      then
        let a25 ← Array.index_usize a22 i1
        let v5 ← Array.index_usize a25 j
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (keygen.seeds.Header × keygen.seeds.Item)) v5 k
        let p1 ←
          (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
        let deals1 ← alloc.vec.Vec.push deals p1
        ok (cont (iter1, deals1))
      else ok (cont (iter1, deals))
    else ok (cont (iter1, deals))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::deals_for]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.deals_for_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (j : Std.Usize)
  (deals : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  (i1 : Std.Usize) :
  Result (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  := do
  loop
    (fun (iter1, deals1) =>
      keygen.coordinator.lists.Coordinator.deals_for_loop0_loop0.body a a1 v v1
      v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16
      a17 a18 a19 a20 a21 a22 a23 a24 b3 c c1 e i v4 s2 c2 j i1 iter1 deals1)
    (iter, deals)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::deals_for]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.deals_for_loop0.body
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (deals : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item))) (alloc.vec.Vec
    (keygen.seeds.Header × keygen.seeds.Item)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done deals)
  | some i =>
    let a ← Array.index_usize self.dealt.items i
    let v ← Array.index_usize a j
    let i1 := alloc.vec.Vec.len v
    let deals1 ←
      keygen.coordinator.lists.Coordinator.deals_for_loop0_loop0
        { start := 0#usize, «end» := i1 } self.ids self.pi self.key self.secret
        self.coordinators self.stage self.paused self.asked self.sent
        self.sent_whole self.replies self.shown self.shown_version
        self.marks_due self.took_over self.marks self.named self.open
        self.whole self.misses self.fails self.level self.best self.moved
        self.idle self.lambda self.dealt.hellos self.dealt.hello_due
        self.dealt.version self.dealt.served self.dealt.headers
        self.dealt.items self.dealt.fresh self.dealt.unseen self.dealt.open
        self.chosen self.circuit self.ending self.rounds self.refusals
        self.stamps self.counts j deals i
    ok (cont (iter1, deals1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::deals_for]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.deals_for_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (deals : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  := do
  loop
    (fun (iter1, deals1) =>
      keygen.coordinator.lists.Coordinator.deals_for_loop0.body self j iter1
      deals1)
    (iter, deals)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::deals_for]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.deals_for
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  := do
  keygen.coordinator.lists.Coordinator.deals_for_loop0
    { start := 0#usize, «end» := params.PARTIES } self j (alloc.vec.Vec.new
    (keygen.seeds.Header × keygen.seeds.Item))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::repair_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.repair_request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result keygen.wire.Request
  := do
  let v ←
    alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone
      self.chosen.list
  let v1 ← keygen.coordinator.lists.Coordinator.deals_for self j
  let v2 ← Array.index_usize self.chosen.forwards j
  let v3 ←
    alloc.vec.CloneVec.clone keygen.seeds.Forward.Insts.CoreCloneClone v2
  let v4 ← keygen.coordinator.circuit.Coordinator.replies self
  let v5 ←
    keygen.coordinator.first_signatures self.circuit.finals params.PARTIES
  let i ← keygen.seeds.COMMITS
  let v6 ← keygen.coordinator.first_signatures self.chosen.commits i
  ok (keygen.wire.Request.Repair v v1 v3 v4 v5 v6)

/-- [nunatak_stateless::keygen::coordinator::REPAIR_FORWARDS]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.coordinator.REPAIR_FORWARDS : Std.Usize := 2#usize

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::ask_holders]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.ask_holders_loop.body
  (self : keygen.coordinator.Coordinator) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (owed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, owed))
  | some h =>
    if owed
    then ok (cont (iter1, true))
    else
      let b ← Array.index_usize self.named h
      if b
      then ok (cont (iter1, false))
      else
        let owed1 ← keygen.coordinator.lists.Coordinator.owes_forward self h l
        ok (cont (iter1, owed1))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::ask_holders]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.ask_holders_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (l : Std.Usize) (owed : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, owed1) =>
      keygen.coordinator.ending.Coordinator.ask_holders_loop.body self l iter1
      owed1)
    (iter, owed)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::ask_holders]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.ask_holders
  (self : keygen.coordinator.Coordinator) (l : Std.Usize) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let (self1, owed) ←
    keygen.coordinator.ending.Coordinator.ask_holders_loop
      { start := 0#usize, «end» := params.PARTIES } self l false
  let i ← self1.ending.forward_rounds + 1#usize
  if owed
  then
    ok (i <= keygen.coordinator.REPAIR_FORWARDS,
      {
        self1
          with
          stage := keygen.coordinator.Stage.RepairForward,
          ending := { self1.ending with forward_rounds := i }
      })
  else
    ok (false,
      {
        self1
          with
          stage := keygen.coordinator.Stage.RepairForward,
          ending := { self1.ending with forward_rounds := i }
      })

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::pair_item]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.pair_item_loop.body
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (l : Std.Usize) (j : Std.Usize) (h : keygen.seeds.Header)
  (iter : core.ops.range.Range Std.Usize) («at» : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some k =>
    let a1 ← Array.index_usize a l
    let v ← Array.index_usize a1 j
    let (h1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v k
    let b ←
      core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray
        64#usize core.cmp.PartialEqU8) h1.table h.table
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, «at»))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::pair_item]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.pair_item_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (l : Std.Usize) (j : Std.Usize) («at» : Option Std.Usize)
  (h : keygen.seeds.Header) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, at1) =>
      keygen.coordinator.ending.Coordinator.pair_item_loop.body a l j h iter1
      at1)
    (iter, «at»)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::pair_item]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.pair_item
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (Option Std.Usize)
  := do
  match self.ending.repairing with
  | none => ok none
  | some l =>
    let header ← Array.index_usize self.dealt.headers l
    match header with
    | none => ok none
    | some h =>
      let o ← Array.index_usize self.circuit.finals j
      let b := core.option.Option.is_some o
      if b
      then
        let a ← Array.index_usize self.dealt.items l
        let v ← Array.index_usize a j
        let i := alloc.vec.Vec.len v
        keygen.coordinator.ending.Coordinator.pair_item_loop
          { start := 0#usize, «end» := i } self.dealt.items l j none h
      else ok none

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::take_repaired]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.take_repaired_loop.body
  (self : keygen.coordinator.Coordinator)
  (iter : core.ops.range.Range Std.Usize) (pairs : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, pairs))
  | some j =>
    if pairs
    then ok (cont (iter1, true))
    else
      let b ← Array.index_usize self.named j
      if b
      then ok (cont (iter1, false))
      else
        let o1 ← keygen.coordinator.ending.Coordinator.pair_item self j
        let pairs1 := core.option.Option.is_some o1
        ok (cont (iter1, pairs1))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::take_repaired]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.take_repaired_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (pairs : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, pairs1) =>
      keygen.coordinator.ending.Coordinator.take_repaired_loop.body self iter1
      pairs1)
    (iter, pairs)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::take_repaired]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.take_repaired
  (self : keygen.coordinator.Coordinator) (l : Std.Usize)
  (sig : alloc.vec.Vec Std.U8) (given : alloc.vec.Vec keygen.wire.Given) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let b ← alloc.vec.Vec.is_empty Global given
  let (b1, self1) ←
    keygen.coordinator.circuit.Coordinator.take_final
      { self with ending := { self.ending with gave := (¬ b) } } l sig given
      true
  if b1
  then
    let (self2, pairs) ←
      keygen.coordinator.ending.Coordinator.take_repaired_loop
        { start := 0#usize, «end» := params.PARTIES } self1 false
    ok (pairs, { self2 with stage := keygen.coordinator.Stage.RepairPair })
  else ok (false, self1)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_repair]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_repair
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  match self.ending.repairing with
  | none => ok self
  | some l =>
    let (o, index_mut_back) ← Array.index_mut_usize self.replies l
    let (o1, o2) := core.option.Option.take o
    let (self1, goes_on) ←
      match o1 with
      | none =>
        let a := index_mut_back o2
        ok ({ self with replies := a }, false)
      | some r =>
        match r with
        | keygen.wire.Reply.Hello _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Deal _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Accept _ _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Complaint c =>
          do
          let a := index_mut_back o2
          let (goes_on1, self2) ←
            keygen.coordinator.lists.Coordinator.take_complaint
              { self with replies := a } l c
          ok (self2, goes_on1)
        | keygen.wire.Reply.Missing _ =>
          do
          let a := index_mut_back o2
          let (goes_on1, self2) ←
            keygen.coordinator.ending.Coordinator.ask_holders
              { self with replies := a } l
          ok (self2, goes_on1)
        | keygen.wire.Reply.Forward _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Commit _ _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Proof _ _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Complain _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.ProofSig _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Ends _ _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Vector _ _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Final sig given =>
          do
          let a := index_mut_back o2
          let (goes_on1, self2) ←
            keygen.coordinator.ending.Coordinator.take_repaired
              { self with replies := a } l sig given
          ok (self2, goes_on1)
        | keygen.wire.Reply.Given _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
        | keygen.wire.Reply.Marks _ _ _ =>
          let a := index_mut_back o2
          ok ({ self with replies := a }, false)
    if goes_on
    then ok self1
    else keygen.coordinator.ending.Coordinator.end_repair self1

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::pair_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.pair_request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (Option keygen.wire.Request)
  := do
  let o ← keygen.coordinator.ending.Coordinator.pair_item self j
  match self.ending.repairing with
  | none => ok none
  | some l =>
    match o with
    | none => ok none
    | some k =>
      let a ← Array.index_usize self.dealt.items l
      let v ← Array.index_usize a j
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (keygen.seeds.Header × keygen.seeds.Item)) v k
      let (header, item) ←
        (BuiltinClone (keygen.seeds.Header × keygen.seeds.Item)).clone p
      ok (some (keygen.wire.Request.PairWith header item))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_pairs]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_pairs_loop.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (o1, index_mut_back) ← Array.index_mut_usize self.replies j
    let (o2, o3) := core.option.Option.take o1
    let (a, a1, v, v1, v2, s, s1, a2, a3, a4, a5, v3, a6, a7, b, a8, a9, a10,
      a11, a12, a13, a14, a15, b1, b2, a16, d, c, c1, e, i, v4, s2, c2, iter2)
      ←
      match o2 with
      | none =>
        let a17 := index_mut_back o3
        ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
          self.stage, self.paused, self.asked, self.sent, self.sent_whole, a17,
          self.shown, self.shown_version, self.marks_due, self.took_over,
          self.marks, self.named, self.open, self.whole, self.misses,
          self.fails, self.level, self.best, self.moved, self.idle,
          self.lambda, self.dealt, self.chosen, self.circuit, self.ending,
          self.rounds, self.refusals, self.stamps, self.counts, iter1)
      | some r =>
        match r with
        | keygen.wire.Reply.Hello _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Deal _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Accept _ _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Complaint _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Missing _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Forward _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Commit _ _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Proof _ _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Complain _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.ProofSig _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Ends _ _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Vector _ _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Final sig given =>
          do
          let a17 := index_mut_back o3
          let s3 := alloc.vec.Vec.deref sig
          let b3 ←
            keygen.coordinator.circuit.Coordinator.final_holds
              { self with replies := a17 } j s3
          let (a18, a19, v5, v6, v7, s4, s5, a20, a21, a22, a23, v8, a24, a25,
            b4, a26, a27, a28, a29, a30, a31, a32, a33, b5, b6, a34, d1, c3,
            c4, e1, i1, v9, s6, c5) ←
            if b3
            then
              do
              let (a35, index_mut_back1) ←
                Array.index_mut_usize self.dealt.unseen j
              let a36 ← Array.update a35 l false
              let a37 := index_mut_back1 a36
              let s7 := alloc.vec.Vec.deref given
              let self1 ←
                keygen.coordinator.ending.Coordinator.keep_all_given
                  {
                    self
                      with
                      replies := a17,
                      dealt := { self.dealt with unseen := a37 }
                  } j s7
              let (a38, index_mut_back2) ←
                Array.index_mut_usize self1.ending.short j
              let a39 ← Array.update a38 l false
              let a40 := index_mut_back2 a39
              ok (self1.ids, self1.pi, self1.key, self1.secret,
                self1.coordinators, self1.stage, self1.paused, self1.asked,
                self1.sent, self1.sent_whole, self1.replies, self1.shown,
                self1.shown_version, self1.marks_due, self1.took_over,
                self1.marks, self1.named, self1.open, self1.whole,
                self1.misses, self1.fails, self1.level, self1.best,
                self1.moved, self1.idle, self1.lambda, self1.dealt,
                self1.chosen, self1.circuit,
                { self1.ending with short := a40 }, self1.rounds,
                self1.refusals, self1.stamps, self1.counts)
            else
              ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
                self.stage, self.paused, self.asked, self.sent,
                self.sent_whole, a17, self.shown, self.shown_version,
                self.marks_due, self.took_over, self.marks, self.named,
                self.open, self.whole, self.misses, self.fails, self.level,
                self.best, self.moved, self.idle, self.lambda, self.dealt,
                self.chosen, self.circuit, self.ending, self.rounds,
                self.refusals, self.stamps, self.counts)
          ok (a18, a19, v5, v6, v7, s4, s5, a20, a21, a22, a23, v8, a24, a25,
            b4, a26, a27, a28, a29, a30, a31, a32, a33, b5, b6, a34, d1, c3,
            c4, e1, i1, v9, s6, c5, iter1)
        | keygen.wire.Reply.Given _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
        | keygen.wire.Reply.Marks _ _ _ =>
          let a17 := index_mut_back o3
          ok (self.ids, self.pi, self.key, self.secret, self.coordinators,
            self.stage, self.paused, self.asked, self.sent, self.sent_whole,
            a17, self.shown, self.shown_version, self.marks_due,
            self.took_over, self.marks, self.named, self.open, self.whole,
            self.misses, self.fails, self.level, self.best, self.moved,
            self.idle, self.lambda, self.dealt, self.chosen, self.circuit,
            self.ending, self.rounds, self.refusals, self.stamps, self.counts,
            iter1)
    if e.gave
    then
      let o4 ← Array.index_usize a2 j
      let b3 := core.option.Option.is_some o4
      if b3
      then
        let a17 ← Array.index_usize d.unseen j
        let b4 ← Array.index_usize a17 l
        if b4
        then
          ok (cont (iter2,
            {
              ids := a,
              pi := a1,
              key := v,
              secret := v1,
              coordinators := v2,
              stage := s,
              paused := s1,
              asked := a2,
              sent := a3,
              sent_whole := a4,
              replies := a5,
              shown := v3,
              shown_version := a6,
              marks_due := a7,
              took_over := b,
              marks := a8,
              named := a9,
              «open» := a10,
              whole := a11,
              misses := a12,
              fails := a13,
              level := a14,
              best := a15,
              moved := b1,
              idle := b2,
              lambda := a16,
              dealt := d,
              chosen := c,
              circuit := c1,
              ending := e,
              rounds := i,
              refusals := v4,
              stamps := s2,
              counts := c2
            }))
        else
          let self1 ←
            keygen.coordinator.ending.Coordinator.make_due
              {
                ids := a,
                pi := a1,
                key := v,
                secret := v1,
                coordinators := v2,
                stage := s,
                paused := s1,
                asked := a2,
                sent := a3,
                sent_whole := a4,
                replies := a5,
                shown := v3,
                shown_version := a6,
                marks_due := a7,
                took_over := b,
                marks := a8,
                named := a9,
                «open» := a10,
                whole := a11,
                misses := a12,
                fails := a13,
                level := a14,
                best := a15,
                moved := b1,
                idle := b2,
                lambda := a16,
                dealt := d,
                chosen := c,
                circuit := c1,
                ending := e,
                rounds := i,
                refusals := v4,
                stamps := s2,
                counts := c2
              } j
          ok (cont (iter2, self1))
      else
        ok (cont (iter2,
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt := d,
            chosen := c,
            circuit := c1,
            ending := e,
            rounds := i,
            refusals := v4,
            stamps := s2,
            counts := c2
          }))
    else
      ok (cont (iter2,
        {
          ids := a,
          pi := a1,
          key := v,
          secret := v1,
          coordinators := v2,
          stage := s,
          paused := s1,
          asked := a2,
          sent := a3,
          sent_whole := a4,
          replies := a5,
          shown := v3,
          shown_version := a6,
          marks_due := a7,
          took_over := b,
          marks := a8,
          named := a9,
          «open» := a10,
          whole := a11,
          misses := a12,
          fails := a13,
          level := a14,
          best := a15,
          moved := b1,
          idle := b2,
          lambda := a16,
          dealt := d,
          chosen := c,
          circuit := c1,
          ending := e,
          rounds := i,
          refusals := v4,
          stamps := s2,
          counts := c2
        }))

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_pairs]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_pairs_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (l : Std.Usize) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      keygen.coordinator.ending.Coordinator.after_pairs_loop.body l iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::ending::{nunatak_stateless::keygen::coordinator::Coordinator}::after_pairs]:
    Source: 'nunatak-stateless/src/keygen/coordinator/ending.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.ending.Coordinator.after_pairs
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  match self.ending.repairing with
  | none => ok self
  | some l =>
    let self1 ←
      keygen.coordinator.ending.Coordinator.after_pairs_loop
        { start := 0#usize, «end» := params.PARTIES } self l
    let self2 ← keygen.coordinator.ending.Coordinator.make_due self1 l
    keygen.coordinator.ending.Coordinator.after_delivery
      { self2 with ending := { self2.ending with repairing := none } }

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::pair_list]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.pair_list_loop.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (x : keygen.seeds.Header)
  (y : keygen.seeds.Header) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let o1 ← Array.index_usize a17 j
    let b4 := core.option.Option.is_some o1
    if b4
    then
      let b5 ← Array.index_usize a9 j
      if b5
      then ok (cont (iter1, count))
      else
        let b6 ←
          keygen.coordinator.lists.Coordinator.has_item
            {
              ids := a,
              pi := a1,
              key := v,
              secret := v1,
              coordinators := v2,
              stage := s,
              paused := s1,
              asked := a2,
              sent := a3,
              sent_whole := a4,
              replies := a5,
              shown := v3,
              shown_version := a6,
              marks_due := a7,
              took_over := b,
              marks := a8,
              named := a9,
              «open» := a10,
              whole := a11,
              misses := a12,
              fails := a13,
              level := a14,
              best := a15,
              moved := b1,
              idle := b2,
              lambda := a16,
              dealt :=
                {
                  hellos := a17,
                  hello_due := a18,
                  version := a19,
                  served := a20,
                  headers := a21,
                  items := a22,
                  fresh := a23,
                  unseen := a24,
                  «open» := b3
                },
              chosen := c,
              circuit := c1,
              ending := e,
              rounds := i,
              refusals := v4,
              stamps := s2,
              counts := c2
            } x j
        if b6
        then
          let b7 ←
            keygen.coordinator.lists.Coordinator.has_item
              {
                ids := a,
                pi := a1,
                key := v,
                secret := v1,
                coordinators := v2,
                stage := s,
                paused := s1,
                asked := a2,
                sent := a3,
                sent_whole := a4,
                replies := a5,
                shown := v3,
                shown_version := a6,
                marks_due := a7,
                took_over := b,
                marks := a8,
                named := a9,
                «open» := a10,
                whole := a11,
                misses := a12,
                fails := a13,
                level := a14,
                best := a15,
                moved := b1,
                idle := b2,
                lambda := a16,
                dealt :=
                  {
                    hellos := a17,
                    hello_due := a18,
                    version := a19,
                    served := a20,
                    headers := a21,
                    items := a22,
                    fresh := a23,
                    unseen := a24,
                    «open» := b3
                  },
                chosen := c,
                circuit := c1,
                ending := e,
                rounds := i,
                refusals := v4,
                stamps := s2,
                counts := c2
              } y j
          if b7
          then let count1 ← count + 1#usize
               ok (cont (iter1, count1))
          else ok (cont (iter1, count))
        else ok (cont (iter1, count))
    else ok (cont (iter1, count))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::pair_list]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.pair_list_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array Std.Usize 4#usize)
  (a20 : Array (Array Std.Usize 4#usize) 4#usize)
  (a21 : Array (Option keygen.seeds.Header) 4#usize)
  (a22 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a23 : Array Bool 4#usize)
  (a24 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts) (x : keygen.seeds.Header)
  (y : keygen.seeds.Header) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) =>
      keygen.coordinator.lists.Coordinator.pair_list_loop.body a a1 v v1 v2 s
      s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 a17 a18
      a19 a20 a21 a22 a23 a24 b3 c c1 e i v4 s2 c2 x y iter1 count1)
    (iter, count)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::pair_list]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.pair_list
  (self : keygen.coordinator.Coordinator) (a : Std.Usize) (b : Std.Usize) :
  Result (Option (alloc.vec.Vec keygen.seeds.Header))
  := do
  let o ← Array.index_usize self.dealt.headers a
  let o1 ← Array.index_usize self.dealt.headers b
  match o with
  | none => ok none
  | some x =>
    match o1 with
    | none => ok none
    | some y =>
      let b1 ← Array.index_usize self.named a
      if b1
      then ok none
      else
        let b2 ← Array.index_usize self.named b
        if b2
        then ok none
        else
          let count ←
            keygen.coordinator.lists.Coordinator.pair_list_loop
              { start := 0#usize, «end» := params.PARTIES } self.ids 
              self.pi self.key self.secret self.coordinators self.stage
              self.paused self.asked self.sent self.sent_whole self.replies
              self.shown self.shown_version self.marks_due self.took_over
              self.marks self.named self.open self.whole self.misses 
              self.fails self.level self.best self.moved self.idle self.lambda
              self.dealt.hellos self.dealt.hello_due self.dealt.version
              self.dealt.served self.dealt.headers self.dealt.items
              self.dealt.fresh self.dealt.unseen self.dealt.open self.chosen
              self.circuit self.ending self.rounds self.refusals self.stamps
              self.counts x y 0#usize
          let i ← params.PARTIES - keygen.seeds.FAULTS
          if count >= i
          then
            let h ← keygen.seeds.Header.Insts.CoreCloneClone.clone x
            let h1 ← keygen.seeds.Header.Insts.CoreCloneClone.clone y
            let y1 ←
              lift (Std.Array.to_slice (Array.make 2#usize [ h, h1 ] : Array
                keygen.seeds.Header 2#usize))
            let ret := alloc.slice.Slice.into_vec y1
            ok (some ret)
          else ok none

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::list_if_due]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.list_if_due_loop0_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a17 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b3 : Bool)
  (a18 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b4 : Bool)
  (a19 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b5 : Bool) (b6 : Bool)
  (a20 : Array Bool 4#usize) (a21 : Array Bool 4#usize)
  (a22 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (a24 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (found : Option (alloc.vec.Vec keygen.seeds.Header)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.vec.Vec keygen.seeds.Header))) (Option (alloc.vec.Vec
    keygen.seeds.Header)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done found)
  | some b7 =>
    let b8 := core.option.Option.is_none found
    if b8
    then
      let found1 ←
        keygen.coordinator.lists.Coordinator.pair_list
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a2,
            sent := a3,
            sent_whole := a4,
            replies := a5,
            shown := v3,
            shown_version := a6,
            marks_due := a7,
            took_over := b,
            marks := a8,
            named := a9,
            «open» := a10,
            whole := a11,
            misses := a12,
            fails := a13,
            level := a14,
            best := a15,
            moved := b1,
            idle := b2,
            lambda := a16,
            dealt := d,
            chosen :=
              {
                list := v4,
                accepts := a17,
                certificate := o,
                shown := b3,
                commits := a18,
                bound := b4,
                endings := a19,
                ended := b5,
                refuted := b6,
                holders := a20,
                missing := a21,
                forwards := a22,
                forwarded := a23
              },
            circuit := c,
            ending := e,
            rounds := i,
            refusals := v5,
            stamps := s2,
            counts := c1
          } a24 b7
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::list_if_due]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.list_if_due_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a17 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b3 : Bool)
  (a18 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b4 : Bool)
  (a19 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b5 : Bool) (b6 : Bool)
  (a20 : Array Bool 4#usize) (a21 : Array Bool 4#usize)
  (a22 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts)
  (found : Option (alloc.vec.Vec keygen.seeds.Header)) (a24 : Std.Usize) :
  Result (Option (alloc.vec.Vec keygen.seeds.Header))
  := do
  loop
    (fun (iter1, found1) =>
      keygen.coordinator.lists.Coordinator.list_if_due_loop0_loop0.body a a1 v
      v1 v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16
      d v4 a17 o b3 a18 b4 a19 b5 b6 a20 a21 a22 a23 c e i v5 s2 c1 a24 iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::list_if_due]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.list_if_due_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a17 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b3 : Bool)
  (a18 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b4 : Bool)
  (a19 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b5 : Bool) (b6 : Bool)
  (a20 : Array Bool 4#usize) (a21 : Array Bool 4#usize)
  (a22 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts) (iter : core.ops.range.Range Std.Usize)
  (found : Option (alloc.vec.Vec keygen.seeds.Header)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.vec.Vec keygen.seeds.Header))) (Option (alloc.vec.Vec
    keygen.seeds.Header)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done found)
  | some a24 =>
    let i1 ← a24 + 1#usize
    let found1 ←
      keygen.coordinator.lists.Coordinator.list_if_due_loop0_loop0
        { start := i1, «end» := params.PARTIES } a a1 v v1 v2 s s1 a2 a3 a4 a5
        v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d v4 a17 o b3 a18 b4
        a19 b5 b6 a20 a21 a22 a23 c e i v5 s2 c1 found a24
    ok (cont (iter1, found1))

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::list_if_due]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.list_if_due_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize) (d : keygen.coordinator.Dealt)
  (v4 : alloc.vec.Vec keygen.seeds.Header)
  (a17 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize)
  (o : Option keygen.seeds.Certificate) (b3 : Bool)
  (a18 : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) (b4 : Bool)
  (a19 : Array (Option ((Array Std.U8 64#usize) × (Array (Option (alloc.vec.Vec
  Std.U8)) 4#usize))) 4#usize) (b5 : Bool) (b6 : Bool)
  (a20 : Array Bool 4#usize) (a21 : Array Bool 4#usize)
  (a22 : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (c : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v5 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c1 : keygen.coordinator.Counts)
  (found : Option (alloc.vec.Vec keygen.seeds.Header)) :
  Result (Option (alloc.vec.Vec keygen.seeds.Header))
  := do
  loop
    (fun (iter1, found1) =>
      keygen.coordinator.lists.Coordinator.list_if_due_loop0.body a a1 v v1 v2
      s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d v4
      a17 o b3 a18 b4 a19 b5 b6 a20 a21 a22 a23 c e i v5 s2 c1 iter1 found1)
    (iter, found)

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::list_if_due]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.list_if_due
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let (b, kept) ←
    if self.chosen.bound
    then ok (true, true)
    else
      let kept1 := core.option.Option.is_some self.chosen.certificate
      ok (false, kept1)
  let self1 ←
    if self.chosen.refuted
    then
      if kept
      then ok { self with chosen := { self.chosen with bound := b } }
      else
        do
        let i ← keygen.coordinator.signers self.chosen.accepts
        let i1 ← keygen.seeds.QUORUM
        if i < i1
        then
          keygen.coordinator.lists.Coordinator.drop_list
            { self with chosen := { self.chosen with bound := b } }
        else ok { self with chosen := { self.chosen with bound := b } }
    else ok { self with chosen := { self.chosen with bound := b } }
  let b1 ← alloc.vec.Vec.is_empty Global self1.chosen.list
  if b1
  then
    let found ←
      keygen.coordinator.lists.Coordinator.list_if_due_loop0
        { start := 0#usize, «end» := params.PARTIES } self1.ids self1.pi
        self1.key self1.secret self1.coordinators self1.stage self1.paused
        self1.asked self1.sent self1.sent_whole self1.replies self1.shown
        self1.shown_version self1.marks_due self1.took_over self1.marks
        self1.named self1.open self1.whole self1.misses self1.fails self1.level
        self1.best self1.moved self1.idle self1.lambda self1.dealt
        self1.chosen.list self1.chosen.accepts self1.chosen.certificate
        self1.chosen.shown self1.chosen.commits self1.chosen.bound
        self1.chosen.endings self1.chosen.ended self1.chosen.refuted
        self1.chosen.holders self1.chosen.missing self1.chosen.forwards
        self1.chosen.forwarded self1.circuit self1.ending self1.rounds
        self1.refusals self1.stamps self1.counts none
    match found with
    | none => ok self1
    | some list => keygen.coordinator.lists.Coordinator.set_list self1 list
  else ok self1

/-- [nunatak_stateless::keygen::coordinator::lists::{nunatak_stateless::keygen::coordinator::Coordinator}::forward_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator/lists.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.lists.Coordinator.forward_request
  (self : keygen.coordinator.Coordinator) («to» : Std.Usize) :
  Result (Option keygen.wire.Request)
  := do
  let o ← Array.index_usize self.dealt.hellos «to»
  match o with
  | none => ok none
  | some hello =>
    let v ←
      alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone
        self.chosen.list
    let h ← keygen.seeds.Hello.Insts.CoreCloneClone.clone hello
    ok (some (keygen.wire.Request.Forward v h))

/-- [nunatak_stateless::keygen::coordinator::stored::disk_digest]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.disk_digest
  (key : Slice Std.U8) (body : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        99#u8, 111#u8, 111#u8, 114#u8, 100#u8, 105#u8, 110#u8, 97#u8, 116#u8,
        111#u8, 114#u8, 45#u8, 100#u8, 105#u8, 115#u8, 107#u8
        ]))
  let c ← bytes.Code.new
  let c1 ← bytes.Code.string c key
  let c2 ← bytes.Code.fixed c1 body
  let s1 := alloc.vec.Vec.deref c2.bytes
  oracle.view s s1

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop0.body
  (d : keygen.coordinator.Dealt) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some j =>
    let o1 ← Array.index_usize d.hellos j
    let b := core.option.Option.is_some o1
    let i ← lift (UScalar.cast_fromBool .U8 b)
    let out1 ← alloc.vec.Vec.push out i
    let o2 ← Array.index_usize d.hellos j
    match o2 with
    | none => ok (cont (iter1, out1))
    | some h =>
      let out2 ← keygen.seeds.Hello.put h out1
      ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop0
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (out : alloc.vec.Vec Std.U8) :
  Result (keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.coordinator.stored.Coordinator.disk_loop0.body
      d iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 2:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop1_loop0.body
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Array.index_usize a j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Forward) v k
    let out1 ← keygen.seeds.Forward.put f out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 2:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (out : alloc.vec.Vec Std.U8) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.stored.Coordinator.disk_loop1_loop0.body a j iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop1.body
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Array.index_usize a j
    let i := alloc.vec.Vec.len v
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let v1 ← Array.index_usize a j
    let i2 := alloc.vec.Vec.len v1
    let out2 ←
      keygen.coordinator.stored.Coordinator.disk_loop1_loop0
        { start := 0#usize, «end» := i2 } a out1 j
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.coordinator.stored.Coordinator.disk_loop1.body
      a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 5:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop2_loop0_loop0.body
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a1 ← Array.index_usize a i
    let v ← Array.index_usize a1 j
    let (h, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v k
    let out1 ← keygen.seeds.Header.put h out
    let a2 ← Array.index_usize a i
    let v1 ← Array.index_usize a2 j
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v1 k
    let out2 ← keygen.seeds.Item.put i1 out1
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 5:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop2_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (out : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.stored.Coordinator.disk_loop2_loop0_loop0.body a i j
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 4:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop2_loop0.body
  (d : keygen.coordinator.Dealt) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some j =>
    let a ← Array.index_usize d.items i
    let v ← Array.index_usize a j
    let i1 := alloc.vec.Vec.len v
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let a1 ← Array.index_usize d.items i
    let v1 ← Array.index_usize a1 j
    let i3 := alloc.vec.Vec.len v1
    let out2 ←
      keygen.coordinator.stored.Coordinator.disk_loop2_loop0_loop0
        { start := 0#usize, «end» := i3 } d.items out1 i j
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 4:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (out : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.stored.Coordinator.disk_loop2_loop0.body d i iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 3:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop2.body
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (d1, out1) ←
      keygen.coordinator.stored.Coordinator.disk_loop2_loop0
        { start := 0#usize, «end» := params.PARTIES } d out i
    ok (cont (iter1, d1, out1))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 3:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop2
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, d1, out1) =>
      keygen.coordinator.stored.Coordinator.disk_loop2.body iter1 d1 out1)
    (iter, d, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 8:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop3_loop0_loop0.body
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a1 ← Array.index_usize a i
    let v ← Array.index_usize a1 j
    let (h, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v k
    let out1 ← keygen.seeds.Header.put h out
    let a2 ← Array.index_usize a i
    let v1 ← Array.index_usize a2 j
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (keygen.seeds.Header × keygen.seeds.Item)) v1 k
    let out2 ← keygen.seeds.Item.put i1 out1
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 8:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop3_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (out : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.stored.Coordinator.disk_loop3_loop0_loop0.body a i j
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 7:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop3_loop0.body
  (d : keygen.coordinator.Dealt) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some j =>
    let a ← Array.index_usize d.items i
    let v ← Array.index_usize a j
    let i1 := alloc.vec.Vec.len v
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let a1 ← Array.index_usize d.items i
    let v1 ← Array.index_usize a1 j
    let i3 := alloc.vec.Vec.len v1
    let out2 ←
      keygen.coordinator.stored.Coordinator.disk_loop3_loop0_loop0
        { start := 0#usize, «end» := i3 } d.items out1 i j
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 7:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (out : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) =>
      keygen.coordinator.stored.Coordinator.disk_loop3_loop0.body d i iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop body 6:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop3.body
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Dealt × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (d1, out1) ←
      keygen.coordinator.stored.Coordinator.disk_loop3_loop0
        { start := 0#usize, «end» := params.PARTIES } d out i
    ok (cont (iter1, d1, out1))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]: loop 6:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk_loop3
  (iter : core.ops.range.Range Std.Usize) (d : keygen.coordinator.Dealt)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, d1, out1) =>
      keygen.coordinator.stored.Coordinator.disk_loop3.body iter1 d1 out1)
    (iter, d, out)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::disk]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.disk
  (self : keygen.coordinator.Coordinator) : Result (alloc.vec.Vec Std.U8) := do
  let i ← oracle.RULES
  let a ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.pi)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let (d, out2) ←
    keygen.coordinator.stored.Coordinator.disk_loop0
      { start := 0#usize, «end» := params.PARTIES } self.dealt out1
  let kept : Bool ←
    if self.chosen.bound
    then ok true
    else ok (core.option.Option.is_some self.chosen.certificate)
  let i1 ← lift (UScalar.cast_fromBool .U8 kept)
  let out3 ← alloc.vec.Vec.push out2 i1
  if kept
  then
    let out4 ← keygen.seeds.put_list self.chosen.list out3
    let out5 ← keygen.wire.put_certificate self.chosen.certificate out4
    let v ←
      keygen.coordinator.first_signatures self.chosen.commits params.PARTIES
    let out6 ← keygen.wire.put_sigs v out5
    let out7 ←
      keygen.coordinator.stored.Coordinator.disk_loop1
        { start := 0#usize, «end» := params.PARTIES } self.chosen.forwards out6
    let out8 ←
      keygen.coordinator.stored.Coordinator.disk_loop2
        { start := 0#usize, «end» := params.PARTIES } d out7
    let s2 := alloc.vec.Vec.deref self.key
    let s3 := alloc.vec.Vec.deref out8
    let digest ← keygen.coordinator.stored.disk_digest s2 s3
    let s4 ← lift (Array.to_slice digest)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out8 s4
  else
    let out4 ←
      keygen.coordinator.stored.Coordinator.disk_loop3
        { start := 0#usize, «end» := params.PARTIES } d out3
    let s2 := alloc.vec.Vec.deref self.key
    let s3 := alloc.vec.Vec.deref out4
    let digest ← keygen.coordinator.stored.disk_digest s2 s3
    let s4 ← lift (Array.to_slice digest)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s4

/-- [nunatak_stateless::keygen::coordinator::{impl core::ops::drop::Drop for nunatak_stateless::keygen::coordinator::Coordinator}::drop]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.Insts.CoreOpsDropDrop.drop
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.secret
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.stamps.fresh
  ok { self with secret := v, stamps := { self.stamps with fresh := a } }

/-- [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Ending}::default]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Ending.Insts.CoreDefaultDefault.default
  : Result keygen.coordinator.Ending := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default keygen.wire.Given
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize ×
      Std.Usize)
  let a ←
    core.default.DefaultArray.default 4#usize Bool.Insts.CoreDefaultDefault
  let a1 ←
    core.default.DefaultArray.default 4#usize Bool.Insts.CoreDefaultDefault
  let a2 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize Bool.Insts.CoreDefaultDefault)
  let a3 ←
    core.default.DefaultArray.default 4#usize Bool.Insts.CoreDefaultDefault
  let a4 ← core.default.DefaultArray.default 4#usize core.default.DefaultUsize
  let o ← core.option.Option.Insts.CoreDefaultDefault.default Std.Usize
  let b ← core.default.DefaultBool.default
  ok
    {
      given := v,
      wanted := v1,
      due := a,
      held := a1,
      short := a2,
      asked := a3,
      tries := a4,
      repairing := o,
      forward_rounds := (core.default.DefaultUsize.default),
      gave := b
    }

/-- [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Dealt}::default]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Dealt.Insts.CoreDefaultDefault.default
  : Result keygen.coordinator.Dealt := do
  let a ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault keygen.seeds.Hello)
  let a1 ←
    core.default.DefaultArray.default 4#usize Bool.Insts.CoreDefaultDefault
  let a2 ← core.default.DefaultArray.default 4#usize core.default.DefaultUsize
  let a3 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize core.default.DefaultUsize)
  let a4 ←
    core.default.DefaultArray.default 4#usize
      (core.option.Option.Insts.CoreDefaultDefault keygen.seeds.Header)
  let a5 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize (alloc.vec.Vec.Insts.CoreDefaultDefault (keygen.seeds.Header ×
      keygen.seeds.Item)))
  let a6 ←
    core.default.DefaultArray.default 4#usize Bool.Insts.CoreDefaultDefault
  let a7 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize Bool.Insts.CoreDefaultDefault)
  let b ← core.default.DefaultBool.default
  ok
    {
      hellos := a,
      hello_due := a1,
      version := a2,
      served := a3,
      headers := a4,
      items := a5,
      fresh := a6,
      unseen := a7,
      «open» := b
    }

/-- [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Counts}::default]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result keygen.coordinator.Counts := do
  ok
    {
      lists := (core.default.DefaultUsize.default),
      repeats := (core.default.DefaultUsize.default),
      complaints := (core.default.DefaultUsize.default)
    }

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::new]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.new
  (purpose : keygen.seeds.Purpose) (key : Slice Std.U8) (secret : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result keygen.coordinator.Coordinator Abort)
  := do
  let «name» ← ext.identity_hash key
  let b ← keygen.seeds.Purpose.well_formed purpose
  if b
  then
    let i := Slice.len key
    if i != ext.ID_PK_LEN
    then ok (core.result.Result.Err Abort.Key)
    else
      let o ← ext.secret_hash secret
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) o
          (some «name»)
      if b1
      then ok (core.result.Result.Err Abort.Key)
      else
        let a := Array.repeat 32#usize 0#u8
        let s ← lift (Array.to_slice fresh)
        let s1 ← lift (Array.to_slice a)
        let b2 ← code.same s s1
        if b2
        then ok (core.result.Result.Err Abort.Key)
        else
          let a1 ←
            core.array.CloneArray.clone (core.clone.CloneallocvecVec
              core.clone.CloneU8) purpose.identities
          let a2 ← keygen.seeds.Purpose.digest purpose
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 key
          let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 secret
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ «name» ] : Array
              (Array Std.U8 64#usize) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let a3 := Array.repeat 4#usize none
          let a4 := Array.repeat 64#usize 0#u8
          let a5 := Array.repeat 4#usize a4
          let a6 := Array.repeat 4#usize false
          let a7 := Array.repeat 4#usize 0#usize
          let a8 := Array.repeat 4#usize false
          let a9 := Array.repeat 4#usize none
          let a10 := Array.repeat 4#usize false
          let a11 := Array.repeat 16#usize false
          let a12 := Array.repeat 4#usize a11
          let a13 := Array.repeat 4#usize false
          let a14 := Array.repeat 4#usize 0#usize
          let a15 := Array.repeat 16#usize 0#usize
          let a16 := Array.repeat 4#usize a15
          let a17 := Array.repeat 4#usize keygen.coordinator.NEW
          let a18 := Array.repeat 4#usize keygen.coordinator.NEW
          let a19 := Array.repeat 64#usize 0#u8
          let d ← keygen.coordinator.Dealt.Insts.CoreDefaultDefault.default
          let c ← keygen.coordinator.Chosen.Insts.CoreDefaultDefault.default
          let c1 ← keygen.coordinator.Circuit.Insts.CoreDefaultDefault.default
          let e ← keygen.coordinator.Ending.Insts.CoreDefaultDefault.default
          let a20 ← link.boxed fresh
          let a21 := Array.repeat 4#usize none
          let c2 ← keygen.coordinator.Counts.Insts.CoreDefaultDefault.default
          ok (core.result.Result.Ok
            {
              ids := a1,
              pi := a2,
              key := v,
              secret := v1,
              coordinators := ret,
              stage := keygen.coordinator.Stage.Run,
              paused := keygen.coordinator.Stage.Run,
              asked := a3,
              sent := a5,
              sent_whole := a6,
              replies := (Array.make 4#usize [ none, none, none, none ]),
              shown := (alloc.vec.Vec.new keygen.seeds.Hello),
              shown_version := a7,
              marks_due := a8,
              took_over := false,
              marks := a9,
              named := a10,
              «open» := a12,
              whole := a13,
              misses := a14,
              fails := a16,
              level := a17,
              best := a18,
              moved := false,
              idle := false,
              lambda := a19,
              dealt := d,
              chosen := c,
              circuit := c1,
              ending := e,
              rounds := 0#usize,
              refusals := (alloc.vec.Vec.new (Std.Usize × Abort)),
              stamps := { fresh := a20, count := 0#u64, awaited := a21 },
              counts := c2
            })
  else ok (core.result.Result.Err Abort.Key)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::take_over]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.take_over_loop.body
  (earlier : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (c : keygen.coordinator.Coordinator)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some k =>
    let v ← Slice.index_usize earlier k
    let s := alloc.vec.Vec.deref v
    let a ← ext.identity_hash s
    let v1 ← alloc.vec.Vec.push c.coordinators a
    ok (cont (iter1, { c with coordinators := v1 }))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::take_over]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.take_over_loop
  (iter : core.ops.range.Range Std.Usize)
  (earlier : Slice (alloc.vec.Vec Std.U8)) (c : keygen.coordinator.Coordinator)
  :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, c1) => keygen.coordinator.Coordinator.take_over_loop.body
      earlier iter1 c1)
    (iter, c)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::take_over]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.take_over
  (purpose : keygen.seeds.Purpose) (key : Slice Std.U8) (secret : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) (earlier : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result keygen.coordinator.Coordinator Abort)
  := do
  let r ← keygen.coordinator.Coordinator.new purpose key secret fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len earlier
    let c ←
      keygen.coordinator.Coordinator.take_over_loop
        { start := 0#usize, «end» := i } earlier val
    let a := Array.repeat 4#usize true
    ok (core.result.Result.Ok { c with marks_due := a, took_over := true })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.coordinator.Coordinator (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_forwards_to]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_forwards_to_loop.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.U8)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) ×
    keygen.coordinator.Coordinator × bytes.Reader × Bool) ((core.result.Result
    Bool Abort) × keygen.coordinator.Coordinator × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done (core.result.Result.Ok ok1, self, r))
  | some _ =>
    let (r1, r2) ← keygen.seeds.Forward.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, self1) ←
        keygen.coordinator.lists.Coordinator.take_forward self val.from j val
      if b
      then ok (cont (iter1, self1, r2, ok1))
      else ok (cont (iter1, self1, r2, false))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (done (r3, self, r2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_forwards_to]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_forwards_to_loop
  (iter : core.ops.range.Range Std.U8) (self : keygen.coordinator.Coordinator)
  (j : Std.Usize) (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1, ok2) =>
      keygen.coordinator.stored.Coordinator.load_forwards_to_loop.body j iter1
      self1 r1 ok2)
    (iter, self, r, ok1)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_forwards_to]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_forwards_to
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (r : bytes.Reader)
  (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    keygen.coordinator.stored.Coordinator.load_forwards_to_loop
      { start := 0#u8, «end» := val } self j r2 ok1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_forwards]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_forwards_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator × bytes.Reader × Bool) ((core.result.Result
    Bool Abort) × keygen.coordinator.Coordinator × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ok1, self, r))
  | some j =>
    let (r1, self1, r2) ←
      keygen.coordinator.stored.Coordinator.load_forwards_to self j r ok1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, self1, r2, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (done (r3, self1, r2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_forwards]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_forwards_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1, ok2) =>
      keygen.coordinator.stored.Coordinator.load_forwards_loop.body iter1 self1
      r1 ok2)
    (iter, self, r, ok1)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_forwards]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_forwards
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  keygen.coordinator.stored.Coordinator.load_forwards_loop
    { start := 0#usize, «end» := params.PARTIES } self r ok1

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::stands_on]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.stands_on
  (self : keygen.coordinator.Coordinator)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (certificate : Option keygen.seeds.Certificate)
  (commits : Array (Option (alloc.vec.Vec Std.U8)) 4#usize) :
  Result Bool
  := do
  match certificate with
  | none =>
    let i ← keygen.coordinator.signers commits
    let i1 ← keygen.seeds.COMMITS
    ok (i >= i1)
  | some c => keygen.coordinator.lists.Coordinator.certified self list c

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_list]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_list
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_list r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.wire.read_certificate r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.wire.read_sigs r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s ←
          lift (Array.to_slice
            (Array.make 6#usize [
              99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
              ]))
        let commits ←
          keygen.coordinator.lists.Coordinator.shown_signatures self val val2 s
        let i ← keygen.coordinator.signers commits
        let i1 := alloc.vec.Vec.len val2
        let ok1 : Bool ←
          if i = i1
          then
            keygen.coordinator.stored.Coordinator.stands_on self val val1
              commits
          else ok false
        let (self1, certificate) ←
          match val1 with
          | none =>
            do
            let self2 ← keygen.coordinator.lists.Coordinator.set_list self val
            ok (self2, none)
          | some c =>
            do
            let s1 ←
              lift (Array.to_slice
                (Array.make 6#usize [
                  97#u8, 99#u8, 99#u8, 101#u8, 112#u8, 116#u8
                  ]))
            let accepts ←
              keygen.coordinator.lists.Coordinator.shown_signatures self val
                c.accepts s1
            let self2 ← keygen.coordinator.lists.Coordinator.set_list self val
            let self3 ←
              keygen.coordinator.lists.Coordinator.note_signers self2 accepts
            ok (self3, val1)
        let self2 ←
          keygen.coordinator.lists.Coordinator.note_signers self1 commits
        let i2 ← keygen.coordinator.signers commits
        let i3 ← keygen.seeds.COMMITS
        keygen.coordinator.stored.Coordinator.load_forwards
          {
            self2
              with
              chosen :=
                {
                  self2.chosen
                    with
                    certificate, shown := true, commits, bound := (i2 >= i3)
                }
          } r6 ok1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame Abort) residual
        ok (r7, self, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (r5, self, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_item]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_item
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) (j : Std.Usize)
  (deal : (keygen.seeds.Header × keygen.seeds.Item)) (ok1 : Bool) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let (header, item) := deal
  let b ← keygen.seeds.Header.valid header self.ids self.pi
  let ok2 : Bool ←
    if b
    then keygen.coordinator.lists.Coordinator.item_fits self header item
    else ok false
  let (header1, item1, ok3) ←
    if ok1
    then
      do
      let (i1, b1) ←
        if header.from = i
        then do
             let b2 ← if item.to = j
                      then ok ok2
                      else ok false
             ok (item, b2)
        else ok (item, false)
      ok (header, i1, b1)
    else ok (header, item, false)
  if ok3
  then
    let self1 ←
      keygen.coordinator.lists.Coordinator.keep_item self header1 item1
    ok (true, self1)
  else ok (false, self)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_items]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_items_loop.body
  (i : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.U8)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) ×
    keygen.coordinator.Coordinator × bytes.Reader × Bool) ((core.result.Result
    Bool Abort) × keygen.coordinator.Coordinator × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done (core.result.Result.Ok ok1, self, r))
  | some _ =>
    let (r1, r2) ← keygen.wire.read_deal r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ok2, self1) ←
        keygen.coordinator.stored.Coordinator.load_item self i j val ok1
      ok (cont (iter1, self1, r2, ok2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (done (r3, self, r2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_items]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_items_loop
  (iter : core.ops.range.Range Std.U8) (self : keygen.coordinator.Coordinator)
  (i : Std.Usize) (j : Std.Usize) (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1, ok2) =>
      keygen.coordinator.stored.Coordinator.load_items_loop.body i j iter1
      self1 r1 ok2)
    (iter, self, r, ok1)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_items]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_items
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) (j : Std.Usize)
  (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    keygen.coordinator.stored.Coordinator.load_items_loop
      { start := 0#u8, «end» := val } self i j r2 ok1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_dealer]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_dealer_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator × bytes.Reader × Bool) ((core.result.Result
    Bool Abort) × keygen.coordinator.Coordinator × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ok1, self, r))
  | some j =>
    let (r1, self1, r2) ←
      keygen.coordinator.stored.Coordinator.load_items self i j r ok1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, self1, r2, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (done (r3, self1, r2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_dealer]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_dealer_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) (r : bytes.Reader)
  (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1, ok2) =>
      keygen.coordinator.stored.Coordinator.load_dealer_loop.body i iter1 self1
      r1 ok2)
    (iter, self, r, ok1)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_dealer]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_dealer
  (self : keygen.coordinator.Coordinator) (i : Std.Usize) (r : bytes.Reader)
  (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  keygen.coordinator.stored.Coordinator.load_dealer_loop
    { start := 0#usize, «end» := params.PARTIES } self i r ok1

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_dealers]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_dealers_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator × bytes.Reader × Bool) ((core.result.Result
    Bool Abort) × keygen.coordinator.Coordinator × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ok1, self, r))
  | some i =>
    let (r1, self1, r2) ←
      keygen.coordinator.stored.Coordinator.load_dealer self i r ok1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, self1, r2, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (done (r3, self1, r2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_dealers]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_dealers_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1, ok2) =>
      keygen.coordinator.stored.Coordinator.load_dealers_loop.body iter1 self1
      r1 ok2)
    (iter, self, r, ok1)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_dealers]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_dealers
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  keygen.coordinator.stored.Coordinator.load_dealers_loop
    { start := 0#usize, «end» := params.PARTIES } self r ok1

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_hello]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_hello
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) (r : bytes.Reader) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  let (r1, r2) ← keygen.disk.read_flag r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let (r3, r4) ← keygen.seeds.Hello.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (b, self1) ←
          keygen.coordinator.lists.Coordinator.take_hello self j val1
        ok (core.result.Result.Ok b, self1, r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame Abort) residual
        ok (r5, self, r4)
    else ok (core.result.Result.Ok true, self, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_hellos]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_hellos_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator × bytes.Reader × Bool) ((core.result.Result
    Bool Abort) × keygen.coordinator.Coordinator × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ok1, self, r))
  | some j =>
    let (r1, self1, r2) ←
      keygen.coordinator.stored.Coordinator.load_hello self j r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if val
      then ok (cont (iter1, self1, r2, ok1))
      else ok (cont (iter1, self1, r2, false))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (done (r3, self1, r2))

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_hellos]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_hellos_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) (ok1 : Bool) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1, ok2) =>
      keygen.coordinator.stored.Coordinator.load_hellos_loop.body iter1 self1
      r1 ok2)
    (iter, self, r, ok1)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load_hellos]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load_hellos
  (self : keygen.coordinator.Coordinator) (r : bytes.Reader) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator ×
    bytes.Reader)
  := do
  keygen.coordinator.stored.Coordinator.load_hellos_loop
    { start := 0#usize, «end» := params.PARTIES } self r true

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::load]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.load
  (self : keygen.coordinator.Coordinator) (bytes1 : Slice Std.U8) :
  Result ((core.result.Result Bool Abort) × keygen.coordinator.Coordinator)
  := do
  let r ← bytes.Reader.new bytes1
  let (r1, self1, r2) ←
    keygen.coordinator.stored.Coordinator.load_hellos self r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.disk.read_flag r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if val1
      then
        let (r5, self2, r6) ←
          keygen.coordinator.stored.Coordinator.load_list self1 r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let ok1 ← if val2
                    then ok val
                    else ok false
          let (r7, self3, r8) ←
            keygen.coordinator.stored.Coordinator.load_dealers self2 r6 ok1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            if val3
            then
              let b ← bytes.Reader.done r8
              ok (core.result.Result.Ok b, self3)
            else ok (core.result.Result.Ok false, self3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Bool (core.convert.FromSame Abort) residual
            ok (r9, self3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame Abort) residual
          ok (r7, self2)
      else
        let (r5, self2, r6) ←
          keygen.coordinator.stored.Coordinator.load_dealers self1 r4 val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          if val2
          then let b ← bytes.Reader.done r6
               ok (core.result.Result.Ok b, self2)
          else ok (core.result.Result.Ok false, self2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame Abort) residual
          ok (r7, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
      ok (r5, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r3, self1)

/-- [nunatak_stateless::keygen::coordinator::stored::{nunatak_stateless::keygen::coordinator::Coordinator}::restart]:
    Source: 'nunatak-stateless/src/keygen/coordinator/stored.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.stored.Coordinator.restart
  (purpose : keygen.seeds.Purpose) (key : Slice Std.U8) (secret : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) (earlier : Slice (alloc.vec.Vec Std.U8))
  (disk : Slice Std.U8) :
  Result (core.result.Result keygen.coordinator.Coordinator Abort)
  := do
  let r ←
    keygen.coordinator.Coordinator.take_over purpose key secret fresh earlier
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len disk
    let i1 ← 4#usize + 64#usize
    let i2 ← i1 + 64#usize
    if i < i2
    then ok (core.result.Result.Err Abort.Key)
    else
      let i3 := Slice.len disk
      let «end» ← i3 - 64#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) disk 
          { «end» }
      let a ← keygen.coordinator.stored.disk_digest key s
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) disk
          { start := «end» }
      let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 a s1
      if b
      then ok (core.result.Result.Err Abort.Key)
      else
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) disk
            { «end» := 4#usize }
        let i4 ← oracle.RULES
        let a1 ← lift (core.num.U32.to_le_bytes i4)
        let b1 ←
          Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s2 a1
        if b1
        then ok (core.result.Result.Err Abort.Key)
        else
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) disk
              { start := 4#usize, «end» := 68#usize }
          let b2 ←
            Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s3 val.pi
          if b2
          then ok (core.result.Result.Err Abort.Key)
          else
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) disk
                { start := 68#usize, «end» }
            let (r1, c) ← keygen.coordinator.stored.Coordinator.load val s4
            match r1 with
            | core.result.Result.Ok b3 =>
              if b3
              then
                let a2 := Array.repeat 4#usize true
                ok (core.result.Result.Ok
                  { c with dealt := { c.dealt with hello_due := a2 } })
              else ok (core.result.Result.Err Abort.Key)
            | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Key)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.coordinator.Coordinator (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Status}::clone]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Status.Insts.CoreCloneClone.clone
  (self : keygen.coordinator.Status) : Result keygen.coordinator.Status := do
  ok self

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Status}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Status.Insts.CoreCloneClone : core.clone.Clone
  keygen.coordinator.Status := {
  clone := keygen.coordinator.Status.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::Copy for nunatak_stateless::keygen::coordinator::Status}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Status.Insts.CoreMarkerCopy : core.marker.Copy
  keygen.coordinator.Status := {
  cloneInst := keygen.coordinator.Status.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::coordinator::Status}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Status.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.coordinator.Status := {
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Status> for nunatak_stateless::keygen::coordinator::Status}::eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Status.Insts.CoreCmpPartialEqStatus.eq
  (self : keygen.coordinator.Status) (other : keygen.coordinator.Status) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Status> for nunatak_stateless::keygen::coordinator::Status}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
impl_def keygen.coordinator.Status.Insts.CoreCmpPartialEqStatus :
  core.cmp.PartialEq keygen.coordinator.Status keygen.coordinator.Status := {
  eq := keygen.coordinator.Status.Insts.CoreCmpPartialEqStatus.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.coordinator.Status.Insts.CoreCmpPartialEqStatus
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Status}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Status.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.coordinator.Status) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Status}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Status.Insts.CoreCmpEq : core.cmp.Eq
  keygen.coordinator.Status := {
  partialEqInst := keygen.coordinator.Status.Insts.CoreCmpPartialEqStatus
  assert_fields_are_eq :=
    keygen.coordinator.Status.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Stage}::clone]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Stage.Insts.CoreCloneClone.clone
  (self : keygen.coordinator.Stage) : Result keygen.coordinator.Stage := do
  ok self

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Stage}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Stage.Insts.CoreCloneClone : core.clone.Clone
  keygen.coordinator.Stage := {
  clone := keygen.coordinator.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::Copy for nunatak_stateless::keygen::coordinator::Stage}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Stage.Insts.CoreMarkerCopy : core.marker.Copy
  keygen.coordinator.Stage := {
  cloneInst := keygen.coordinator.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::coordinator::Stage}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.coordinator.Stage := {
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Stage}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.coordinator.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Stage}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Stage.Insts.CoreCmpEq : core.cmp.Eq
  keygen.coordinator.Stage := {
  partialEqInst := keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq :=
    keygen.coordinator.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::Copy for nunatak_stateless::keygen::coordinator::Ask}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Ask.Insts.CoreMarkerCopy : core.marker.Copy
  keygen.coordinator.Ask := {
  cloneInst := keygen.coordinator.Ask.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::coordinator::Ask}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Ask.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.coordinator.Ask := {
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Ask> for nunatak_stateless::keygen::coordinator::Ask}::eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Ask.Insts.CoreCmpPartialEqAsk.eq
  (self : keygen.coordinator.Ask) (other : keygen.coordinator.Ask) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | keygen.coordinator.Ask.Marks => ok true
    | keygen.coordinator.Ask.Hello => ok true
    | keygen.coordinator.Ask.Deal => ok true
    | keygen.coordinator.Ask.List __self_0 =>
      match other with
      | keygen.coordinator.Ask.Marks => ok true
      | keygen.coordinator.Ask.Hello => ok true
      | keygen.coordinator.Ask.Deal => ok true
      | keygen.coordinator.Ask.List __arg1_0 =>
        core.cmp.impls.PartialEqBool.eq __self_0 __arg1_0
      | keygen.coordinator.Ask.Forward _ => ok true
      | keygen.coordinator.Ask.Commit _ => ok true
      | keygen.coordinator.Ask.Prove => ok true
      | keygen.coordinator.Ask.Ends => ok true
      | keygen.coordinator.Ask.Sign => ok true
      | keygen.coordinator.Ask.Cubes => ok true
      | keygen.coordinator.Ask.Key => ok true
      | keygen.coordinator.Ask.Final => ok true
      | keygen.coordinator.Ask.Tags _ _ => ok true
      | keygen.coordinator.Ask.Repair => ok true
      | keygen.coordinator.Ask.Pair => ok true
    | keygen.coordinator.Ask.Forward __self_0 =>
      match other with
      | keygen.coordinator.Ask.Marks => ok true
      | keygen.coordinator.Ask.Hello => ok true
      | keygen.coordinator.Ask.Deal => ok true
      | keygen.coordinator.Ask.List _ => ok true
      | keygen.coordinator.Ask.Forward __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | keygen.coordinator.Ask.Commit _ => ok true
      | keygen.coordinator.Ask.Prove => ok true
      | keygen.coordinator.Ask.Ends => ok true
      | keygen.coordinator.Ask.Sign => ok true
      | keygen.coordinator.Ask.Cubes => ok true
      | keygen.coordinator.Ask.Key => ok true
      | keygen.coordinator.Ask.Final => ok true
      | keygen.coordinator.Ask.Tags _ _ => ok true
      | keygen.coordinator.Ask.Repair => ok true
      | keygen.coordinator.Ask.Pair => ok true
    | keygen.coordinator.Ask.Commit __self_0 =>
      match other with
      | keygen.coordinator.Ask.Marks => ok true
      | keygen.coordinator.Ask.Hello => ok true
      | keygen.coordinator.Ask.Deal => ok true
      | keygen.coordinator.Ask.List _ => ok true
      | keygen.coordinator.Ask.Forward _ => ok true
      | keygen.coordinator.Ask.Commit __arg1_0 =>
        core.cmp.impls.PartialEqBool.eq __self_0 __arg1_0
      | keygen.coordinator.Ask.Prove => ok true
      | keygen.coordinator.Ask.Ends => ok true
      | keygen.coordinator.Ask.Sign => ok true
      | keygen.coordinator.Ask.Cubes => ok true
      | keygen.coordinator.Ask.Key => ok true
      | keygen.coordinator.Ask.Final => ok true
      | keygen.coordinator.Ask.Tags _ _ => ok true
      | keygen.coordinator.Ask.Repair => ok true
      | keygen.coordinator.Ask.Pair => ok true
    | keygen.coordinator.Ask.Prove => ok true
    | keygen.coordinator.Ask.Ends => ok true
    | keygen.coordinator.Ask.Sign => ok true
    | keygen.coordinator.Ask.Cubes => ok true
    | keygen.coordinator.Ask.Key => ok true
    | keygen.coordinator.Ask.Final => ok true
    | keygen.coordinator.Ask.Tags __self_0 __self_1 =>
      match other with
      | keygen.coordinator.Ask.Marks => ok true
      | keygen.coordinator.Ask.Hello => ok true
      | keygen.coordinator.Ask.Deal => ok true
      | keygen.coordinator.Ask.List _ => ok true
      | keygen.coordinator.Ask.Forward _ => ok true
      | keygen.coordinator.Ask.Commit _ => ok true
      | keygen.coordinator.Ask.Prove => ok true
      | keygen.coordinator.Ask.Ends => ok true
      | keygen.coordinator.Ask.Sign => ok true
      | keygen.coordinator.Ask.Cubes => ok true
      | keygen.coordinator.Ask.Key => ok true
      | keygen.coordinator.Ask.Final => ok true
      | keygen.coordinator.Ask.Tags __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | keygen.coordinator.Ask.Repair => ok true
      | keygen.coordinator.Ask.Pair => ok true
    | keygen.coordinator.Ask.Repair => ok true
    | keygen.coordinator.Ask.Pair => ok true
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Ask> for nunatak_stateless::keygen::coordinator::Ask}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
impl_def keygen.coordinator.Ask.Insts.CoreCmpPartialEqAsk : core.cmp.PartialEq
  keygen.coordinator.Ask keygen.coordinator.Ask := {
  eq := keygen.coordinator.Ask.Insts.CoreCmpPartialEqAsk.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.coordinator.Ask.Insts.CoreCmpPartialEqAsk
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Ask}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Ask.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.coordinator.Ask) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Ask}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Ask.Insts.CoreCmpEq : core.cmp.Eq keygen.coordinator.Ask
  := {
  partialEqInst := keygen.coordinator.Ask.Insts.CoreCmpPartialEqAsk
  assert_fields_are_eq :=
    keygen.coordinator.Ask.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Counts}::clone]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : keygen.coordinator.Counts) : Result keygen.coordinator.Counts := do
  ok self

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::clone::Clone for nunatak_stateless::keygen::coordinator::Counts}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  keygen.coordinator.Counts := {
  clone := keygen.coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::Copy for nunatak_stateless::keygen::coordinator::Counts}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  keygen.coordinator.Counts := {
  cloneInst := keygen.coordinator.Counts.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Counts}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  keygen.coordinator.Counts := {
  default := keygen.coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::coordinator::Counts}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.coordinator.Counts := {
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Counts> for nunatak_stateless::keygen::coordinator::Counts}::eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : keygen.coordinator.Counts) (other : keygen.coordinator.Counts) :
  Result Bool
  := do
  if self.lists = other.lists
  then
    if self.repeats = other.repeats
    then ok (self.complaints = other.complaints)
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::keygen::coordinator::Counts> for nunatak_stateless::keygen::coordinator::Counts}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
impl_def keygen.coordinator.Counts.Insts.CoreCmpPartialEqCounts :
  core.cmp.PartialEq keygen.coordinator.Counts keygen.coordinator.Counts := {
  eq := keygen.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::cmp::Eq for nunatak_stateless::keygen::coordinator::Counts}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq
  keygen.coordinator.Counts := {
  partialEqInst := keygen.coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    keygen.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::coordinator::ROUND_CAP]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.coordinator.ROUND_CAP : Std.Usize := 200#usize

/-- [nunatak_stateless::keygen::coordinator::MARKS_EVERY]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.coordinator.MARKS_EVERY : Std.Usize := 16#usize

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Dealt}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Dealt.Insts.CoreDefaultDefault : core.default.Default
  keygen.coordinator.Dealt := {
  default := keygen.coordinator.Dealt.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Chosen}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Chosen.Insts.CoreDefaultDefault : core.default.Default
  keygen.coordinator.Chosen := {
  default := keygen.coordinator.Chosen.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Check}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Check.Insts.CoreDefaultDefault : core.default.Default
  keygen.coordinator.Check := {
  default := keygen.coordinator.Check.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Circuit}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Circuit.Insts.CoreDefaultDefault : core.default.Default
  keygen.coordinator.Circuit := {
  default := keygen.coordinator.Circuit.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::default::Default for nunatak_stateless::keygen::coordinator::Ending}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Ending.Insts.CoreDefaultDefault : core.default.Default
  keygen.coordinator.Ending := {
  default := keygen.coordinator.Ending.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::keygen::coordinator::{impl core::ops::drop::Drop for nunatak_stateless::keygen::coordinator::Coordinator}]
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.coordinator.Coordinator := {
  drop := keygen.coordinator.Coordinator.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::coordinator::second_pass]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.second_pass
  (ask : keygen.coordinator.Ask) (reply : Option keygen.wire.Reply) :
  Result Bool
  := do
  let b : Bool ←
    match ask with
    | keygen.coordinator.Ask.Marks => ok true
    | keygen.coordinator.Ask.Hello => ok true
    | keygen.coordinator.Ask.Deal => ok true
    | keygen.coordinator.Ask.List _ => ok false
    | keygen.coordinator.Ask.Forward _ => ok true
    | keygen.coordinator.Ask.Commit _ => ok false
    | keygen.coordinator.Ask.Prove => ok false
    | keygen.coordinator.Ask.Ends => ok false
    | keygen.coordinator.Ask.Sign => ok true
    | keygen.coordinator.Ask.Cubes => ok false
    | keygen.coordinator.Ask.Key => ok false
    | keygen.coordinator.Ask.Final => ok false
    | keygen.coordinator.Ask.Tags _ _ => ok false
    | keygen.coordinator.Ask.Repair => ok false
    | keygen.coordinator.Ask.Pair => ok false
  if b
  then ok true
  else
    match reply with
    | none => ok false
    | some r =>
      match r with
      | keygen.wire.Reply.Hello _ => ok false
      | keygen.wire.Reply.Deal _ => ok false
      | keygen.wire.Reply.Accept _ _ => ok false
      | keygen.wire.Reply.Complaint _ => ok false
      | keygen.wire.Reply.Missing _ => ok false
      | keygen.wire.Reply.Forward _ => ok false
      | keygen.wire.Reply.Commit _ _ => ok false
      | keygen.wire.Reply.Proof _ _ => ok false
      | keygen.wire.Reply.Complain _ => ok false
      | keygen.wire.Reply.ProofSig _ => ok false
      | keygen.wire.Reply.Ends _ _ => ok false
      | keygen.wire.Reply.Vector _ _ => ok false
      | keygen.wire.Reply.Final _ _ => ok false
      | keygen.wire.Reply.Given _ => ok false
      | keygen.wire.Reply.Marks _ _ _ => ok true

/-- [nunatak_stateless::keygen::coordinator::of_products]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.of_products
  (ask : keygen.coordinator.Ask) : Result Bool := do
  match ask with
  | keygen.coordinator.Ask.Marks => ok false
  | keygen.coordinator.Ask.Hello => ok false
  | keygen.coordinator.Ask.Deal => ok false
  | keygen.coordinator.Ask.List _ => ok true
  | keygen.coordinator.Ask.Forward _ => ok false
  | keygen.coordinator.Ask.Commit _ => ok true
  | keygen.coordinator.Ask.Prove => ok true
  | keygen.coordinator.Ask.Ends => ok true
  | keygen.coordinator.Ask.Sign => ok true
  | keygen.coordinator.Ask.Cubes => ok false
  | keygen.coordinator.Ask.Key => ok false
  | keygen.coordinator.Ask.Final => ok false
  | keygen.coordinator.Ask.Tags _ _ => ok false
  | keygen.coordinator.Ask.Repair => ok false
  | keygen.coordinator.Ask.Pair => ok false

/-- [nunatak_stateless::keygen::coordinator::rests_on]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.rests_on
  (ask : keygen.coordinator.Ask) : Result Std.Usize := do
  match ask with
  | keygen.coordinator.Ask.Marks => ok 0#usize
  | keygen.coordinator.Ask.Hello => ok 0#usize
  | keygen.coordinator.Ask.Deal => ok 0#usize
  | keygen.coordinator.Ask.List _ => ok 0#usize
  | keygen.coordinator.Ask.Forward _ => ok 1#usize
  | keygen.coordinator.Ask.Commit _ => ok 1#usize
  | keygen.coordinator.Ask.Prove => ok 2#usize
  | keygen.coordinator.Ask.Ends => ok 3#usize
  | keygen.coordinator.Ask.Sign => ok 3#usize
  | keygen.coordinator.Ask.Cubes => ok 4#usize
  | keygen.coordinator.Ask.Key => ok 5#usize
  | keygen.coordinator.Ask.Final => ok 6#usize
  | keygen.coordinator.Ask.Tags _ _ => ok 0#usize
  | keygen.coordinator.Ask.Repair => ok 0#usize
  | keygen.coordinator.Ask.Pair => ok 0#usize

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::published]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.published
  (self : keygen.coordinator.Coordinator) :
  Result (Option keygen.published.Published)
  := do
  let i ← keygen.coordinator.signers self.circuit.finals
  if i <= keygen.seeds.FAULTS
  then ok none
  else
    let replies ← keygen.coordinator.circuit.Coordinator.replies self
    let s := alloc.vec.Vec.deref replies
    let o ← keygen.ending self.pi self.lambda s
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (kd, _) := val
      let s1 := alloc.vec.Vec.deref replies
      let v ←
        keygen.coordinator.first_signatures self.circuit.finals params.PARTIES
      let p ← keygen.published.Published.of kd s1 v
      ok (some p)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        keygen.published.Published residual

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::status]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.status
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Status
  := do
  match self.stage with
  | keygen.coordinator.Stage.Run => ok keygen.coordinator.Status.Going
  | keygen.coordinator.Stage.Deliver => ok keygen.coordinator.Status.Deliver
  | keygen.coordinator.Stage.Tags => ok keygen.coordinator.Status.Going
  | keygen.coordinator.Stage.RepairHello => ok keygen.coordinator.Status.Going
  | keygen.coordinator.Stage.RepairDeal => ok keygen.coordinator.Status.Going
  | keygen.coordinator.Stage.RepairForward =>
    ok keygen.coordinator.Status.Going
  | keygen.coordinator.Stage.RepairOpen => ok keygen.coordinator.Status.Going
  | keygen.coordinator.Stage.RepairPair => ok keygen.coordinator.Status.Going
  | keygen.coordinator.Stage.Done => ok keygen.coordinator.Status.Done
  | keygen.coordinator.Stage.Failed => ok keygen.coordinator.Status.Failed

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::named]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.impl.named
  (self : keygen.coordinator.Coordinator) : Result (Array Bool 4#usize) := do
  ok self.named

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::counts]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.impl.counts
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Counts
  := do
  ok self.counts

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::refusals]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.impl.refusals
  (self : keygen.coordinator.Coordinator) :
  Result (Slice (Std.Usize × Abort))
  := do
  ok (alloc.vec.Vec.deref self.refusals)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::awaits]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.awaits
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize) :
  Result Bool
  := do
  if party1 >= params.PARTIES
  then ok false
  else
    let o ← Array.index_usize self.asked party1
    let b := core.option.Option.is_some o
    let request : Bool ←
      if b
      then
        do
        let o1 ← Array.index_usize self.replies party1
        ok (core.option.Option.is_none o1)
      else ok false
    let b1 ← Array.index_usize self.ending.due party1
    let delivery : Bool ←
      if b1
      then
        do
        let o1 ← Array.index_usize self.stamps.awaited party1
        ok (core.option.Option.is_some o1)
      else ok false
    if request
    then ok true
    else ok delivery

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::settle]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.settle
  (self : keygen.coordinator.Coordinator) (idle : Bool) :
  Result keygen.coordinator.Coordinator
  := do
  let self1 ← keygen.coordinator.lists.Coordinator.list_if_due self
  let b ← alloc.vec.Vec.is_empty Global self1.chosen.list
  if b
  then ok self1
  else
    if self1.chosen.ended
    then ok { self1 with stage := keygen.coordinator.Stage.Done }
    else
      let self2 ←
        keygen.coordinator.circuit.Coordinator.open_round self1 0#usize
      let self3 ←
        keygen.coordinator.circuit.Coordinator.open_round self2 1#usize
      let self4 ← keygen.coordinator.circuit.Coordinator.weigh_check self3
      let self5 ←
        keygen.coordinator.circuit.Coordinator.weigh_opening self4 0#usize
      let self6 ←
        keygen.coordinator.circuit.Coordinator.weigh_opening self5 1#usize
      let i ← keygen.coordinator.signers self6.circuit.finals
      let i1 ← keygen.seeds.QUORUM
      if i >= i1
      then keygen.coordinator.ending.Coordinator.begin_delivery self6
      else
        let i2 ← keygen.coordinator.signers self6.circuit.finals
        if i2 <= keygen.seeds.FAULTS
        then keygen.coordinator.circuit.Coordinator.mend_windows self6 idle
        else ok self6

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_whole]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.weigh_whole
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask) (reply : Option keygen.wire.Reply)
  (second : Bool) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  match reply with
  | none => ok (false, self)
  | some r =>
    match r with
    | keygen.wire.Reply.Hello _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Deal _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Accept _ _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Complaint c =>
      keygen.coordinator.lists.Coordinator.take_complaint self j c
    | keygen.wire.Reply.Missing _ =>
      keygen.coordinator.lists.Coordinator.take_missing self j
    | keygen.wire.Reply.Forward _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Commit _ _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Proof _ _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Complain provers =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      let i ← keygen.coordinator.rests_on ask
      if i > 3#usize
      then
        let s := alloc.vec.Vec.deref provers
        keygen.coordinator.circuit.Coordinator.take_complain self1 j s
      else keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.ProofSig _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Ends _ _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Vector _ _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Final _ _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Given _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply
    | keygen.wire.Reply.Marks _ _ _ =>
      let self1 ←
        if second
        then ok self
        else keygen.coordinator.lists.Coordinator.handed self j
      keygen.coordinator.Coordinator.weigh self1 j ask reply

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_one]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.weigh_one
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask) (second : Bool) :
  Result keygen.coordinator.Coordinator
  := do
  let (_, index_mut_back) ← Array.index_mut_usize self.asked j
  let (o, index_mut_back1) ← Array.index_mut_usize self.replies j
  let (reply, o1) := core.option.Option.take o
  let b ← Array.index_usize self.sent_whole j
  let (self1, passed) ←
    if b
    then
      do
      let a := index_mut_back none
      let a1 := index_mut_back1 o1
      let (passed1, self2) ←
        keygen.coordinator.Coordinator.weigh_whole
          { self with asked := a, replies := a1 } j ask reply second
      ok (self2, passed1)
    else
      do
      let a := index_mut_back none
      let a1 := index_mut_back1 o1
      let (passed1, self2) ←
        keygen.coordinator.Coordinator.weigh
          { self with asked := a, replies := a1 } j ask reply
      ok (self2, passed1)
  let self2 ←
    do
    massert (passed || (j < 4#usize))
    if passed
    then ok self1
    else
      let i ← keygen.coordinator.slot ask
      let a ← Array.index_usize self1.fails j
      let i1 ← Array.index_usize a i
      let i2 ← i1 + 1#usize
      let (a1, index_mut_back2) ← Array.index_mut_usize self1.fails j
      let a2 ← Array.update a1 i i2
      let b1 ← Array.index_usize self1.whole j
      let b2 : Bool ←
        if b1
        then ok true
        else do
             let i3 ← keygen.coordinator.rests_on ask
             ok (i3 > 0#usize)
      let a3 ← Array.update self1.whole j b2
      let a4 := index_mut_back2 a2
      ok { self1 with whole := a3, fails := a4 }
  let b1 ← keygen.coordinator.of_products ask
  if b1
  then
    let i ← lift (UScalar.cast_fromBool .Usize (¬ passed))
    let i1 ← Array.index_usize self2.misses j
    let i2 ← i1 + i
    let a ← Array.update self2.misses j i2
    massert (j < 4#usize)
    let i3 ← keygen.coordinator.slot ask
    let (a1, index_mut_back2) ← Array.index_mut_usize self2.open j
    let a2 ← Array.update a1 i3 (¬ passed)
    let a3 := index_mut_back2 a2
    ok { self2 with «open» := a3, misses := a }
  else ok self2

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_all]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.weigh_all_loop.body
  (second : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator) keygen.coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let asked ← Array.index_usize self.asked j
    match asked with
    | none => ok (cont (iter1, self))
    | some ask =>
      let o1 ← Array.index_usize self.replies j
      let b ← keygen.coordinator.second_pass ask o1
      if b = second
      then
        let self1 ← keygen.coordinator.Coordinator.weigh_one self j ask second
        ok (cont (iter1, self1))
      else ok (cont (iter1, self))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_all]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.weigh_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (second : Bool) :
  Result keygen.coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => keygen.coordinator.Coordinator.weigh_all_loop.body
      second iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::weigh_all]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.weigh_all
  (self : keygen.coordinator.Coordinator) (second : Bool) :
  Result keygen.coordinator.Coordinator
  := do
  keygen.coordinator.Coordinator.weigh_all_loop
    { start := 0#usize, «end» := params.PARTIES } self second

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::after_run]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.after_run
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let self1 ←
    keygen.coordinator.Coordinator.weigh_all { self with moved := false } false
  let self2 ← keygen.coordinator.Coordinator.weigh_all self1 true
  keygen.coordinator.Coordinator.settle { self2 with idle := (¬ self2.moved) }
    (¬ self2.moved)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::advance]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.advance_loop.body
  (self : keygen.coordinator.Coordinator)
  (iter : core.ops.range.Range Std.Usize) (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (keygen.coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, any))
  | some j =>
    if any
    then ok (cont (iter1, true))
    else
      let o1 ← Array.index_usize self.asked j
      let any1 := core.option.Option.is_some o1
      ok (cont (iter1, any1))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::advance]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.advance_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (any : Bool) :
  Result (keygen.coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, any1) => keygen.coordinator.Coordinator.advance_loop.body self
      iter1 any1)
    (iter, any)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::advance]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.advance
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let (self1, any) ←
    keygen.coordinator.Coordinator.advance_loop
      { start := 0#usize, «end» := params.PARTIES } self false
  if any
  then
    let self2 ←
      match self1.stage with
      | keygen.coordinator.Stage.Run =>
        keygen.coordinator.Coordinator.after_run self1
      | keygen.coordinator.Stage.Deliver => ok self1
      | keygen.coordinator.Stage.Tags =>
        keygen.coordinator.ending.Coordinator.after_tags self1
      | keygen.coordinator.Stage.RepairHello =>
        keygen.coordinator.ending.Coordinator.after_repair_hello self1
      | keygen.coordinator.Stage.RepairDeal =>
        keygen.coordinator.ending.Coordinator.after_repair_items self1
      | keygen.coordinator.Stage.RepairForward =>
        keygen.coordinator.ending.Coordinator.after_repair_items self1
      | keygen.coordinator.Stage.RepairOpen =>
        keygen.coordinator.ending.Coordinator.after_repair self1
      | keygen.coordinator.Stage.RepairPair =>
        keygen.coordinator.ending.Coordinator.after_pairs self1
      | keygen.coordinator.Stage.Done => ok self1
      | keygen.coordinator.Stage.Failed => ok self1
    let a := Array.repeat 4#usize none
    ok { self2 with asked := a }
  else ok self1

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::bare_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.bare_request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask) :
  Result (Option keygen.wire.Request)
  := do
  match ask with
  | keygen.coordinator.Ask.Marks => ok (some keygen.wire.Request.Marks)
  | keygen.coordinator.Ask.Hello => ok (some keygen.wire.Request.Start)
  | keygen.coordinator.Ask.Deal =>
    let v ←
      alloc.vec.CloneVec.clone keygen.seeds.Hello.Insts.CoreCloneClone
        self.shown
    ok (some (keygen.wire.Request.Hellos v))
  | keygen.coordinator.Ask.List points =>
    let v ←
      alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone
        self.chosen.list
    let v1 ← keygen.coordinator.lists.Coordinator.deals_for self j
    let v2 ← Array.index_usize self.chosen.forwards j
    let v3 ←
      alloc.vec.CloneVec.clone keygen.seeds.Forward.Insts.CoreCloneClone v2
    let v4 ←
      keygen.coordinator.circuit.Coordinator.windows_sent self 0#usize points
    ok (some (keygen.wire.Request.List v v1 v3 v4))
  | keygen.coordinator.Ask.Forward «to» =>
    keygen.coordinator.lists.Coordinator.forward_request self «to»
  | keygen.coordinator.Ask.Commit points =>
    let o ← keygen.coordinator.circuit.Coordinator.certificate_sent self
    let v ← Array.index_usize self.circuit.opened 0#usize
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
    let v2 ←
      keygen.coordinator.circuit.Coordinator.windows_sent self 1#usize points
    ok (some (keygen.wire.Request.Commit o v1 v2))
  | keygen.coordinator.Ask.Prove =>
    let v ← Array.index_usize self.circuit.opened 1#usize
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
    let v2 ← keygen.coordinator.circuit.Coordinator.all_windows self
    ok (some (keygen.wire.Request.Prove v1 v2))
  | keygen.coordinator.Ask.Ends =>
    let r ← keygen.coordinator.circuit.Coordinator.ends_request self j
    ok (some r)
  | keygen.coordinator.Ask.Sign => ok (some keygen.wire.Request.SignProof)
  | keygen.coordinator.Ask.Cubes =>
    let r ← keygen.coordinator.circuit.Coordinator.cubes_request self j
    ok (some r)
  | keygen.coordinator.Ask.Key =>
    keygen.coordinator.circuit.Coordinator.opening_request self j 0#usize
  | keygen.coordinator.Ask.Final =>
    keygen.coordinator.circuit.Coordinator.opening_request self j 1#usize
  | keygen.coordinator.Ask.Tags «to» about =>
    ok (some (keygen.wire.Request.Tags «to» about))
  | keygen.coordinator.Ask.Repair =>
    let r ← keygen.coordinator.ending.Coordinator.repair_request self j
    ok (some r)
  | keygen.coordinator.Ask.Pair =>
    keygen.coordinator.ending.Coordinator.pair_request self j

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::whole_request]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.whole_request_loop.body
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask)
  (before : Array keygen.coordinator.Ask 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (steps : alloc.vec.Vec keygen.wire.Request) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.wire.Request)) (Option keygen.wire.Request))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let o1 ← keygen.coordinator.Coordinator.bare_request self j ask
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let steps1 ← alloc.vec.Vec.push steps val
      ok (done (some (keygen.wire.Request.Whole steps1)))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          keygen.wire.Request residual
      ok (done o2)
  | some k =>
    let a ← Array.index_usize before k
    let o1 ← keygen.coordinator.Coordinator.bare_request self j a
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let steps1 ← alloc.vec.Vec.push steps val
      ok (cont (iter1, steps1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          keygen.wire.Request residual
      ok (done o2)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::whole_request]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.whole_request_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask)
  (before : Array keygen.coordinator.Ask 6#usize)
  (steps : alloc.vec.Vec keygen.wire.Request) :
  Result (Option keygen.wire.Request)
  := do
  loop
    (fun (iter1, steps1) =>
      keygen.coordinator.Coordinator.whole_request_loop.body self j ask before
      iter1 steps1)
    (iter, steps)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::whole_request]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.whole_request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask) :
  Result (Option keygen.wire.Request)
  := do
  let i ← keygen.coordinator.rests_on ask
  keygen.coordinator.Coordinator.whole_request_loop
    { start := 0#usize, «end» := i } self j ask
    (Array.make 6#usize [
      keygen.coordinator.Ask.List false, keygen.coordinator.Ask.Commit false,
      keygen.coordinator.Ask.Prove, keygen.coordinator.Ask.Ends,
      keygen.coordinator.Ask.Cubes, keygen.coordinator.Ask.Key
      ]) (alloc.vec.Vec.new keygen.wire.Request)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::goes_whole]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.goes_whole
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask) :
  Result Bool
  := do
  let b : Bool ←
    match ask with
    | keygen.coordinator.Ask.Marks => ok false
    | keygen.coordinator.Ask.Hello => ok false
    | keygen.coordinator.Ask.Deal => ok false
    | keygen.coordinator.Ask.List _ => ok false
    | keygen.coordinator.Ask.Forward _ => ok true
    | keygen.coordinator.Ask.Commit _ => ok false
    | keygen.coordinator.Ask.Prove => ok false
    | keygen.coordinator.Ask.Ends => ok false
    | keygen.coordinator.Ask.Sign => ok false
    | keygen.coordinator.Ask.Cubes => ok false
    | keygen.coordinator.Ask.Key => ok false
    | keygen.coordinator.Ask.Final => ok false
    | keygen.coordinator.Ask.Tags _ _ => ok false
    | keygen.coordinator.Ask.Repair => ok false
    | keygen.coordinator.Ask.Pair => ok false
  let (self1, alone) ←
    if b
    then
      do
      let alone1 ← Array.index_usize self.chosen.missing j
      ok (self, alone1)
    else ok (self, false)
  let b1 ←
    keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self1.stage
      keygen.coordinator.Stage.Run
  if b1
  then
    let b2 ← Array.index_usize self1.whole j
    if b2
    then
      let i ← keygen.coordinator.rests_on ask
      if i > 0#usize
      then ok (¬ alone)
      else ok false
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::request]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.request
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (ask : keygen.coordinator.Ask) :
  Result (Option keygen.wire.Request)
  := do
  let b ← keygen.coordinator.Coordinator.goes_whole self j ask
  if b
  then keygen.coordinator.Coordinator.whole_request self j ask
  else
    match ask with
    | keygen.coordinator.Ask.Marks =>
      keygen.coordinator.Coordinator.bare_request self j
        keygen.coordinator.Ask.Marks
    | keygen.coordinator.Ask.Hello =>
      keygen.coordinator.Coordinator.bare_request self j
        keygen.coordinator.Ask.Hello
    | keygen.coordinator.Ask.Deal =>
      keygen.coordinator.Coordinator.bare_request self j
        keygen.coordinator.Ask.Deal
    | keygen.coordinator.Ask.List _ =>
      keygen.coordinator.Coordinator.bare_request self j ask
    | keygen.coordinator.Ask.Forward _ =>
      keygen.coordinator.Coordinator.bare_request self j ask
    | keygen.coordinator.Ask.Commit _ =>
      let «at» ← keygen.coordinator.circuit.Coordinator.view_after self 0#usize
      let o ← keygen.coordinator.Coordinator.bare_request self j ask
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At «at» r))
    | keygen.coordinator.Ask.Prove =>
      let «at» ← keygen.coordinator.circuit.Coordinator.view_after self 1#usize
      let o ←
        keygen.coordinator.Coordinator.bare_request self j
          keygen.coordinator.Ask.Prove
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At «at» r))
    | keygen.coordinator.Ask.Ends =>
      let («at», _) ← keygen.coordinator.circuit.Coordinator.check_context self
      let o ←
        keygen.coordinator.Coordinator.bare_request self j
          keygen.coordinator.Ask.Ends
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At «at» r))
    | keygen.coordinator.Ask.Sign =>
      let («at», _) ← keygen.coordinator.circuit.Coordinator.check_context self
      let o ←
        keygen.coordinator.Coordinator.bare_request self j
          keygen.coordinator.Ask.Sign
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At «at» r))
    | keygen.coordinator.Ask.Cubes =>
      let («at», _) ← keygen.coordinator.circuit.Coordinator.check_context self
      let o ←
        keygen.coordinator.Coordinator.bare_request self j
          keygen.coordinator.Ask.Cubes
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At «at» r))
    | keygen.coordinator.Ask.Key =>
      let «at» ← keygen.coordinator.circuit.Coordinator.view_after self 2#usize
      let o ←
        keygen.coordinator.Coordinator.bare_request self j
          keygen.coordinator.Ask.Key
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At «at» r))
    | keygen.coordinator.Ask.Final =>
      let «at» ← keygen.coordinator.circuit.Coordinator.view_after self 3#usize
      let o ←
        keygen.coordinator.Coordinator.bare_request self j
          keygen.coordinator.Ask.Final
      match o with
      | none => ok none
      | some r => ok (some (keygen.wire.Request.At «at» r))
    | keygen.coordinator.Ask.Tags _ _ =>
      keygen.coordinator.Coordinator.bare_request self j ask
    | keygen.coordinator.Ask.Repair =>
      keygen.coordinator.Coordinator.bare_request self j
        keygen.coordinator.Ask.Repair
    | keygen.coordinator.Ask.Pair =>
      keygen.coordinator.Coordinator.bare_request self j
        keygen.coordinator.Ask.Pair

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::choices]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.choices_loop0.body
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec keygen.coordinator.Ask) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.coordinator.Ask)) (keygen.coordinator.Coordinator × (alloc.vec.Vec
    keygen.coordinator.Ask)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some «to» =>
    let b ← keygen.coordinator.lists.Coordinator.owes_forward self j «to»
    if b
    then
      let b1 ← Array.index_usize self.chosen.missing «to»
      if b1
      then
        let i ← Array.index_usize self.level «to»
        if i = keygen.coordinator.NEW
        then
          let out1 ←
            alloc.vec.Vec.push out (keygen.coordinator.Ask.Forward «to»)
          ok (cont (iter1, out1))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::choices]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.choices_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (out : alloc.vec.Vec keygen.coordinator.Ask) :
  Result (keygen.coordinator.Coordinator × (alloc.vec.Vec
    keygen.coordinator.Ask))
  := do
  loop
    (fun (iter1, out1) => keygen.coordinator.Coordinator.choices_loop0.body
      self j iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::choices]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.choices_loop1.body
  (j : Std.Usize) (steps : Array keygen.coordinator.Ask 3#usize)
  (levels : Array Std.U8 3#usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator)
  (out : alloc.vec.Vec keygen.coordinator.Ask) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.coordinator.Coordinator × (alloc.vec.Vec keygen.coordinator.Ask))
    (keygen.coordinator.Coordinator × (alloc.vec.Vec keygen.coordinator.Ask)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some k =>
    let b ← keygen.coordinator.circuit.Coordinator.waits self j
    let (self1, iter2, held) ←
      if b
      then
        do
        let (c, b1) ←
          if k = 0#usize
          then ok (self, true)
          else do
               let held1 ← Array.index_usize self.whole j
               ok (self, held1)
        ok (c, iter1, b1)
      else ok (self, iter1, false)
    let a ← Array.index_usize self1.circuit.check.again j
    let b1 ← Array.index_usize a k
    if b1
    then
      let i ← Array.index_usize self1.level j
      let i1 ← Array.index_usize levels k
      if i >= i1
      then
        if held
        then ok (cont (iter2, self1, out))
        else
          let a1 ← Array.index_usize steps k
          let out1 ← alloc.vec.Vec.push out a1
          ok (cont (iter2, self1, out1))
      else ok (cont (iter2, self1, out))
    else ok (cont (iter2, self1, out))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::choices]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.choices_loop1
  (iter : core.ops.range.Range Std.Usize)
  (self : keygen.coordinator.Coordinator) (j : Std.Usize)
  (out : alloc.vec.Vec keygen.coordinator.Ask)
  (steps : Array keygen.coordinator.Ask 3#usize)
  (levels : Array Std.U8 3#usize) :
  Result (keygen.coordinator.Coordinator × (alloc.vec.Vec
    keygen.coordinator.Ask))
  := do
  loop
    (fun (iter1, self1, out1) =>
      keygen.coordinator.Coordinator.choices_loop1.body j steps levels iter1
      self1 out1)
    (iter, self, out)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::choices]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.choices
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (alloc.vec.Vec keygen.coordinator.Ask)
  := do
  let step ← keygen.coordinator.Coordinator.next_step self j
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      keygen.coordinator.Ask.Insts.CoreCmpPartialEqAsk step (some
      (keygen.coordinator.Ask.List false))
  let (self1, early) ←
    if b
    then
      do
      let v ← Array.index_usize self.circuit.windows 0#usize
      let early1 ← alloc.vec.Vec.is_empty Global v
      ok (self, early1)
    else ok (self, false)
  let (out, early1) ←
    match step with
    | none => ok (alloc.vec.Vec.new keygen.coordinator.Ask, early)
    | some s =>
      do
      let v ←
        if early
        then ok (alloc.vec.Vec.new keygen.coordinator.Ask)
        else alloc.vec.Vec.push (alloc.vec.Vec.new keygen.coordinator.Ask) s
      ok (v, early)
  let b1 ← keygen.coordinator.circuit.Coordinator.signature_due self1 j
  let out1 ←
    if b1
    then alloc.vec.Vec.push out keygen.coordinator.Ask.Sign
    else ok out
  let b2 ← keygen.coordinator.lists.Coordinator.owes_deal self1 j
  let out2 ←
    if b2
    then alloc.vec.Vec.push out1 keygen.coordinator.Ask.Deal
    else ok out1
  let (self2, out3) ←
    keygen.coordinator.Coordinator.choices_loop0
      { start := 0#usize, «end» := params.PARTIES } self1 j out2
  let (self3, out4) ←
    if early1
    then
      do
      let out5 ← alloc.vec.Vec.push out3 (keygen.coordinator.Ask.List false)
      ok (self2, out5)
    else
      do
      let i ← Array.index_usize self2.level j
      let (d, v) ←
        if i >= keygen.coordinator.ACCEPTED
        then
          do
          let b3 ← Array.index_usize self2.dealt.fresh j
          let v1 ←
            if b3
            then alloc.vec.Vec.push out3 (keygen.coordinator.Ask.List false)
            else ok out3
          ok (self2.dealt, v1)
        else ok (self2.dealt, out3)
      ok ({ self2 with dealt := d }, v)
  let (self4, out5) ←
    keygen.coordinator.Coordinator.choices_loop1
      { start := 0#usize, «end» := 3#usize } self3 j out4
      (Array.make 3#usize [
        keygen.coordinator.Ask.Ends, keygen.coordinator.Ask.Cubes,
        keygen.coordinator.Ask.Key
        ])
      (Array.make 3#usize [
        keygen.coordinator.ENDED, keygen.coordinator.CUBED,
        keygen.coordinator.KEYED
        ])
  let (self5, stalls) ←
    match step with
    | none => ok (self4, true)
    | some s =>
      do
      massert (j < 4#usize)
      let i ← keygen.coordinator.slot s
      let a ← Array.index_usize self4.fails j
      let i1 ← Array.index_usize a i
      massert (j < 4#usize)
      let i2 ← keygen.coordinator.slot keygen.coordinator.Ask.Marks
      let a1 ← Array.index_usize self4.fails j
      let i3 ← Array.index_usize a1 i2
      let i4 ← 1#usize + i3
      let i5 ← 3#usize * i4
      ok (self4, decide (i1 > i5))
  if stalls
  then
    if self5.idle
    then
      let i ← keygen.coordinator.signers self5.circuit.finals
      if i <= keygen.seeds.FAULTS
      then alloc.vec.Vec.push out5 keygen.coordinator.Ask.Marks
      else ok out5
    else ok out5
  else ok out5

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::run_ask]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.run_ask_loop.body
  (a : Array (Array Std.Usize 16#usize) 4#usize) (j : Std.Usize)
  (choices : alloc.vec.Vec keygen.coordinator.Ask)
  (iter : core.ops.range.Range Std.Usize)
  (best : Option keygen.coordinator.Ask) (least : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    keygen.coordinator.Ask) × Std.Usize) (Option keygen.coordinator.Ask))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some k =>
    massert (j < 4#usize)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.coordinator.Ask) choices k
    let i ← keygen.coordinator.slot a1
    let a2 ← Array.index_usize a j
    let failed ← Array.index_usize a2 i
    if failed < least
    then
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keygen.coordinator.Ask) choices k
      ok (cont (iter1, some a3, failed))
    else ok (cont (iter1, best, least))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::run_ask]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.run_ask_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.Usize 16#usize) 4#usize) (j : Std.Usize)
  (choices : alloc.vec.Vec keygen.coordinator.Ask)
  (best : Option keygen.coordinator.Ask) (least : Std.Usize) :
  Result (Option keygen.coordinator.Ask)
  := do
  loop
    (fun (iter1, best1, least1) =>
      keygen.coordinator.Coordinator.run_ask_loop.body a j choices iter1 best1
      least1)
    (iter, best, least)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::run_ask]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.run_ask
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (Option keygen.coordinator.Ask)
  := do
  let b ← Array.index_usize self.marks_due j
  if b
  then ok (some keygen.coordinator.Ask.Marks)
  else
    let o ← Array.index_usize self.dealt.hellos j
    let b1 := core.option.Option.is_none o
    if b1
    then ok (some keygen.coordinator.Ask.Hello)
    else
      let b2 ← Array.index_usize self.dealt.hello_due j
      if b2
      then ok (some keygen.coordinator.Ask.Hello)
      else
        let o1 ← Array.index_usize self.dealt.headers j
        let b3 := core.option.Option.is_none o1
        if b3
        then
          let b4 ← keygen.coordinator.lists.Coordinator.owes_deal self j
          if b4
          then ok (some keygen.coordinator.Ask.Deal)
          else ok none
        else
          let choices ← keygen.coordinator.Coordinator.choices self j
          let i := alloc.vec.Vec.len choices
          keygen.coordinator.Coordinator.run_ask_loop
            { start := 0#usize, «end» := i } self.fails j choices none
            core.num.Usize.MAX

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::ask_for]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.ask_for
  (self : keygen.coordinator.Coordinator) (j : Std.Usize) :
  Result (Option keygen.coordinator.Ask)
  := do
  let b ← Array.index_usize self.named j
  if b
  then ok none
  else
    let repaired ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        core.cmp.PartialEqUsize self.ending.repairing (some j)
    match self.stage with
    | keygen.coordinator.Stage.Run =>
      keygen.coordinator.Coordinator.run_ask self j
    | keygen.coordinator.Stage.Deliver => ok none
    | keygen.coordinator.Stage.Tags =>
      keygen.coordinator.ending.Coordinator.tags_ask self j
    | keygen.coordinator.Stage.RepairHello =>
      if repaired
      then ok (some keygen.coordinator.Ask.Hello)
      else
        let o ← Array.index_usize self.dealt.hellos j
        let b1 := core.option.Option.is_none o
        if b1
        then ok (some keygen.coordinator.Ask.Hello)
        else ok none
    | keygen.coordinator.Stage.RepairDeal =>
      let b1 ← keygen.coordinator.lists.Coordinator.owes_deal self j
      if b1
      then ok (some keygen.coordinator.Ask.Deal)
      else ok none
    | keygen.coordinator.Stage.RepairForward =>
      keygen.coordinator.ending.Coordinator.repair_forward_ask self j
    | keygen.coordinator.Stage.RepairOpen =>
      if repaired
      then ok (some keygen.coordinator.Ask.Repair)
      else ok none
    | keygen.coordinator.Stage.RepairPair =>
      let o ← keygen.coordinator.ending.Coordinator.pair_item self j
      let b1 := core.option.Option.is_some o
      if b1
      then ok (some keygen.coordinator.Ask.Pair)
      else ok none
    | keygen.coordinator.Stage.Done => ok none
    | keygen.coordinator.Stage.Failed => ok none

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::build]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.build_loop0.body
  (a : Array Bool 4#usize) (d : keygen.coordinator.Dealt)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec keygen.seeds.Hello) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.seeds.Hello)) ((alloc.vec.Vec keygen.seeds.Hello) ×
    keygen.coordinator.Dealt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, d))
  | some j =>
    let o1 ← Array.index_usize d.hellos j
    match o1 with
    | none => ok (cont (iter1, v))
    | some h =>
      let b ← Array.index_usize a j
      if b
      then ok (cont (iter1, v))
      else
        let h1 ← keygen.seeds.Hello.Insts.CoreCloneClone.clone h
        let v1 ← alloc.vec.Vec.push v h1
        ok (cont (iter1, v1))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::build]: loop 0:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.build_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec keygen.seeds.Hello) (a : Array Bool 4#usize)
  (d : keygen.coordinator.Dealt) :
  Result ((alloc.vec.Vec keygen.seeds.Hello) × keygen.coordinator.Dealt)
  := do
  loop
    (fun (iter1, v1) => keygen.coordinator.Coordinator.build_loop0.body a d
      iter1 v1)
    (iter, v)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::build]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.build_loop1.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage) (v3 : alloc.vec.Vec keygen.seeds.Hello)
  (a2 : Array Std.Usize 4#usize) (a3 : Array Bool 4#usize) (b : Bool)
  (a4 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a5 : Array Bool 4#usize) (a6 : Array (Array Bool 16#usize) 4#usize)
  (a7 : Array Bool 4#usize) (a8 : Array Std.Usize 4#usize)
  (a9 : Array (Array Std.Usize 16#usize) 4#usize) (a10 : Array Std.U8 4#usize)
  (a11 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a12 : Array Std.U8 64#usize)
  (a13 : Array (Option keygen.seeds.Hello) 4#usize) (a14 : Array Bool 4#usize)
  (a15 : Array (Array Std.Usize 4#usize) 4#usize)
  (a16 : Array (Option keygen.seeds.Header) 4#usize)
  (a17 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (c2 : keygen.coordinator.Counts)
  (iter : core.ops.range.Range Std.Usize)
  (a20 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a21 : Array (Array Std.U8 64#usize) 4#usize) (a22 : Array Bool 4#usize)
  (a23 : Array (Option keygen.wire.Reply) 4#usize)
  (s2 : keygen.coordinator.Stamps)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    keygen.coordinator.Ask) 4#usize) × (Array (Array Std.U8 64#usize) 4#usize)
    × (Array Bool 4#usize) × (Array (Option keygen.wire.Reply) 4#usize) ×
    keygen.coordinator.Stamps × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8)))) ((Array (Option keygen.coordinator.Ask) 4#usize) × (Array (Array
    Std.U8 64#usize) 4#usize) × (Array Bool 4#usize) × (Array (Option
    keygen.wire.Reply) 4#usize) × keygen.coordinator.Stamps × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a20, a21, a22, a23, s2, out))
  | some j =>
    let a24 ← Array.update a20 j none
    massert (j < 4#usize)
    let (o1, index_mut_back) ← Array.index_mut_usize a23 j
    let a25 := index_mut_back o1
    let a26 ← Array.update a25 j none
    let o2 ←
      keygen.coordinator.Coordinator.ask_for
        {
          ids := a,
          pi := a1,
          key := v,
          secret := v1,
          coordinators := v2,
          stage := s,
          paused := s1,
          asked := a24,
          sent := a21,
          sent_whole := a22,
          replies := a26,
          shown := v3,
          shown_version := a2,
          marks_due := a3,
          took_over := b,
          marks := a4,
          named := a5,
          «open» := a6,
          whole := a7,
          misses := a8,
          fails := a9,
          level := a10,
          best := a11,
          moved := b1,
          idle := b2,
          lambda := a12,
          dealt :=
            {
              hellos := a13,
              hello_due := a14,
              version := a2,
              served := a15,
              headers := a16,
              items := a17,
              fresh := a18,
              unseen := a19,
              «open» := b3
            },
          chosen := c,
          circuit := c1,
          ending := e,
          rounds := i,
          refusals := v4,
          stamps := s2,
          counts := c2
        } j
    match o2 with
    | none => ok (cont (iter1, a24, a21, a22, a26, s2, out))
    | some ask =>
      let o3 ←
        keygen.coordinator.Coordinator.request
          {
            ids := a,
            pi := a1,
            key := v,
            secret := v1,
            coordinators := v2,
            stage := s,
            paused := s1,
            asked := a24,
            sent := a21,
            sent_whole := a22,
            replies := a26,
            shown := v3,
            shown_version := a2,
            marks_due := a3,
            took_over := b,
            marks := a4,
            named := a5,
            «open» := a6,
            whole := a7,
            misses := a8,
            fails := a9,
            level := a10,
            best := a11,
            moved := b1,
            idle := b2,
            lambda := a12,
            dealt :=
              {
                hellos := a13,
                hello_due := a14,
                version := a2,
                served := a15,
                headers := a16,
                items := a17,
                fresh := a18,
                unseen := a19,
                «open» := b3
              },
            chosen := c,
            circuit := c1,
            ending := e,
            rounds := i,
            refusals := v4,
            stamps := s2,
            counts := c2
          } j ask
      match o3 with
      | none => ok (cont (iter1, a24, a21, a22, a26, s2, out))
      | some r =>
        let v5 ← keygen.wire.Request.encode r
        let s3 := alloc.vec.Vec.deref v5
        let (bytes1, s4) ← keygen.coordinator.Stamps.put s2 a1 s3
        let a27 ← Array.update a24 j o2
        let b4 : Bool ←
          match r with
          | keygen.wire.Request.Start => ok false
          | keygen.wire.Request.Hellos _ => ok false
          | keygen.wire.Request.List _ _ _ _ => ok false
          | keygen.wire.Request.Forward _ _ => ok false
          | keygen.wire.Request.Commit _ _ _ => ok false
          | keygen.wire.Request.Prove _ _ => ok false
          | keygen.wire.Request.Ends _ => ok false
          | keygen.wire.Request.SignProof => ok false
          | keygen.wire.Request.Cubes _ _ => ok false
          | keygen.wire.Request.Key _ _ => ok false
          | keygen.wire.Request.Final _ _ => ok false
          | keygen.wire.Request.Tags _ _ => ok false
          | keygen.wire.Request.Repair _ _ _ _ _ _ => ok false
          | keygen.wire.Request.PairWith _ _ => ok false
          | keygen.wire.Request.Marks => ok false
          | keygen.wire.Request.At _ _ => ok false
          | keygen.wire.Request.Whole _ => ok true
        let a28 ← Array.update a22 j b4
        let s5 := alloc.vec.Vec.deref bytes1
        let a29 ← keygen.wire.answers a1 j s5
        let a30 ← Array.update a21 j a29
        let out1 ← alloc.vec.Vec.push out (j, bytes1)
        ok (cont (iter1, a27, a30, a28, a26, s4, out1))

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::build]: loop 1:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.build_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (s : keygen.coordinator.Stage)
  (s1 : keygen.coordinator.Stage)
  (a2 : Array (Option keygen.coordinator.Ask) 4#usize)
  (a3 : Array (Array Std.U8 64#usize) 4#usize) (a4 : Array Bool 4#usize)
  (a5 : Array (Option keygen.wire.Reply) 4#usize)
  (v3 : alloc.vec.Vec keygen.seeds.Hello) (a6 : Array Std.Usize 4#usize)
  (a7 : Array Bool 4#usize) (b : Bool)
  (a8 : Array (Option (Array Std.U8 64#usize)) 4#usize)
  (a9 : Array Bool 4#usize) (a10 : Array (Array Bool 16#usize) 4#usize)
  (a11 : Array Bool 4#usize) (a12 : Array Std.Usize 4#usize)
  (a13 : Array (Array Std.Usize 16#usize) 4#usize) (a14 : Array Std.U8 4#usize)
  (a15 : Array Std.U8 4#usize) (b1 : Bool) (b2 : Bool)
  (a16 : Array Std.U8 64#usize)
  (a17 : Array (Option keygen.seeds.Hello) 4#usize) (a18 : Array Bool 4#usize)
  (a19 : Array (Array Std.Usize 4#usize) 4#usize)
  (a20 : Array (Option keygen.seeds.Header) 4#usize)
  (a21 : Array (Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
  4#usize) 4#usize) (a22 : Array Bool 4#usize)
  (a23 : Array (Array Bool 4#usize) 4#usize) (b3 : Bool)
  (c : keygen.coordinator.Chosen) (c1 : keygen.coordinator.Circuit)
  (e : keygen.coordinator.Ending) (i : Std.Usize)
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (s2 : keygen.coordinator.Stamps)
  (c2 : keygen.coordinator.Counts)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result ((Array (Option keygen.coordinator.Ask) 4#usize) × (Array (Array
    Std.U8 64#usize) 4#usize) × (Array Bool 4#usize) × (Array (Option
    keygen.wire.Reply) 4#usize) × keygen.coordinator.Stamps × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, a24, a25, a26, a27, s3, out1) =>
      keygen.coordinator.Coordinator.build_loop1.body a a1 v v1 v2 s s1 v3 a6
      a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 a17 a18 a19 a20 a21 a22 a23
      b3 c c1 e i v4 c2 iter1 a24 a25 a26 a27 s3 out1)
    (iter, a2, a3, a4, a5, s2, out)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::build]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.build
  (self : keygen.coordinator.Coordinator) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) ×
    keygen.coordinator.Coordinator)
  := do
  let (v, d) ←
    keygen.coordinator.Coordinator.build_loop0
      { start := 0#usize, «end» := params.PARTIES } (alloc.vec.Vec.new
      keygen.seeds.Hello) self.named self.dealt
  let (a, a1, a2, a3, s, out) ←
    keygen.coordinator.Coordinator.build_loop1
      { start := 0#usize, «end» := params.PARTIES } self.ids self.pi 
      self.key self.secret self.coordinators self.stage self.paused self.asked
      self.sent self.sent_whole self.replies v d.version self.marks_due
      self.took_over self.marks self.named self.open self.whole self.misses
      self.fails self.level self.best self.moved self.idle self.lambda 
      d.hellos d.hello_due d.served d.headers d.items d.fresh d.unseen 
      d.open self.chosen self.circuit self.ending self.rounds self.refusals
      self.stamps self.counts (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec
      Std.U8)))
  ok (out,
    {
      self
        with
        asked := a,
        sent := a1,
        sent_whole := a2,
        replies := a3,
        shown := v,
        shown_version := d.version,
        dealt := d,
        stamps := s
    })

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::pause]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.pause
  (self : keygen.coordinator.Coordinator) :
  Result keygen.coordinator.Coordinator
  := do
  let s ← keygen.coordinator.Coordinator.status self
  let b ←
    keygen.coordinator.Status.Insts.CoreCmpPartialEqStatus.eq s
      keygen.coordinator.Status.Going
  if b
  then
    ok
      {
        self
          with
          stage := keygen.coordinator.Stage.Failed, paused := self.stage
      }
  else ok self

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::requests]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.requests
  (self : keygen.coordinator.Coordinator) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) ×
    keygen.coordinator.Coordinator)
  := do
  let self1 ← keygen.coordinator.Coordinator.advance self
  let i ← self1.rounds + 1#usize
  let self2 ←
    if i > keygen.coordinator.ROUND_CAP
    then keygen.coordinator.Coordinator.pause { self1 with rounds := i }
    else ok { self1 with rounds := i }
  let b ←
    core.num.Usize.is_multiple_of self2.rounds keygen.coordinator.MARKS_EVERY
  let (a, c) ←
    if b
    then
      do
      let i1 ← keygen.coordinator.signers self2.circuit.finals
      let a1 ←
        if i1 <= keygen.seeds.FAULTS
        then ok (Array.repeat 4#usize true)
        else ok self2.marks_due
      ok (a1, self2.circuit)
    else ok (self2.marks_due, self2.circuit)
  let (out, self3) ←
    keygen.coordinator.Coordinator.build
      { self2 with marks_due := a, circuit := c }
  let b1 ← alloc.vec.Vec.is_empty Global out
  let (self4, out1) ←
    if b1
    then
      do
      let b2 ←
        keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self3.stage
          keygen.coordinator.Stage.Run
      if b2
      then
        let i1 ← keygen.coordinator.signers self3.circuit.finals
        if i1 <= keygen.seeds.FAULTS
        then
          let self5 ←
            keygen.coordinator.circuit.Coordinator.mend_windows self3 true
          let (out2, self6) ← keygen.coordinator.Coordinator.build self5
          ok (self6, out2)
        else ok (self3, out)
      else ok (self3, out)
    else ok (self3, out)
  let b2 ← alloc.vec.Vec.is_empty Global out1
  let (self5, out2) ←
    if b2
    then
      do
      let b3 ←
        keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self4.stage
          keygen.coordinator.Stage.Run
      if b3
      then
        let (out3, self6) ←
          keygen.coordinator.Coordinator.build { self4 with idle := true }
        ok (self6, out3)
      else ok (self4, out1)
    else ok (self4, out1)
  let b3 ← alloc.vec.Vec.is_empty Global out2
  if b3
  then let self6 ← keygen.coordinator.Coordinator.pause self5
       ok (out2, self6)
  else ok (out2, self5)

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::resume]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.resume
  (self : keygen.coordinator.Coordinator) :
  Result (Bool × keygen.coordinator.Coordinator)
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default
      keygen.coordinator.Stage.Insts.CoreCmpPartialEqStage self.stage
      keygen.coordinator.Stage.Failed
  if b
  then ok (false, self)
  else ok (true, { self with stage := self.paused, rounds := 0#usize })

/-- [nunatak_stateless::keygen::coordinator::{nunatak_stateless::keygen::coordinator::Coordinator}::take]:
    Source: 'nunatak-stateless/src/keygen/coordinator.rs' -/
def _root_.nunatak_stateless.keygen.coordinator.Coordinator.take
  (self : keygen.coordinator.Coordinator) (party1 : Std.Usize)
  (reply : core.result.Result (alloc.vec.Vec Std.U8) Abort) :
  Result keygen.coordinator.Coordinator
  := do
  if party1 >= params.PARTIES
  then ok self
  else
    let o ← Array.index_usize self.asked party1
    let b := core.option.Option.is_none o
    if b
    then ok self
    else
      let read ←
        match reply with
        | core.result.Result.Ok bytes1 =>
          let s := alloc.vec.Vec.deref bytes1
          keygen.wire.Reply.decode_named s
        | core.result.Result.Err e => ok (core.result.Result.Err e)
      match read with
      | core.result.Result.Ok p =>
        let (answers, r) := p
        let a ← Array.index_usize self.sent party1
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 answers a
        massert ((¬ b1) || (party1 < 4#usize))
        if b1
        then
          let (o1, index_mut_back) ← Array.index_mut_usize self.replies party1
          let a1 := index_mut_back o1
          let a2 ← Array.update a1 party1 (some r)
          ok { self with replies := a2 }
        else ok self
      | core.result.Result.Err e =>
        keygen.coordinator.Coordinator.keep_refusal self party1 e

end nunatak_stateless
