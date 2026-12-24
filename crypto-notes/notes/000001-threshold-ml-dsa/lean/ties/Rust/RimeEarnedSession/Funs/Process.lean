-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedSession.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::process::KEPT]
    Source: 'rime-earned/src/process.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.process.KEPT : Std.Usize := 64#usize

/-- [rime_earned::process::NAMES]
    Source: 'rime-earned/src/process.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.process.NAMES : Std.Usize := 64#usize

/-- [rime_earned::process::SEAT]
    Source: 'rime-earned/src/process.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.process.SEAT : Result Std.Usize := do
  let i ← process.NAMES + 8#usize
  i + 2#usize

/-- [rime_earned::process::place_of]: loop body 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.place_of_loop.body
  (sets : Slice Std.U64) (set : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let i ← Slice.index_usize sets a
    if i = set
    then ok (cont (iter1, a))
    else ok (cont (iter1, found))

/-- [rime_earned::process::place_of]: loop 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (sets : Slice Std.U64)
  (set : Std.U64) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => process.place_of_loop.body sets set iter1 found1)
    (iter, found)

/-- [rime_earned::process::place_of]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.place_of
  (sets : Slice Std.U64) (set : Std.U64) : Result Std.Usize := do
  let found := Slice.len sets
  let i := Slice.len sets
  process.place_of_loop { start := 0#usize, «end» := i } sets set found

/-- [rime_earned::process::stir]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.stir (check : Std.U64) (word : Std.U64) : Result Std.U64 := do
  let i ← lift (check ^^^ word)
  let x ← lift (core.num.U64.wrapping_mul i 11400714819323198485#u64)
  let i1 ← x >>> 32#i32
  ok (x ^^^ i1)

/-- [rime_earned::process::check_of]: loop body 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.check_of_loop0.body
  (gid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (check : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done check)
  | some a =>
    let i ← Array.index_usize gid a
    let i1 ← lift (core.convert.num.FromU64U8.from i)
    let check1 ← process.stir check i1
    ok (cont (iter1, check1))

/-- [rime_earned::process::check_of]: loop 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.check_of_loop0
  (iter : core.ops.range.Range Std.Usize) (gid : Array Std.U8 64#usize)
  (check : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, check1) => process.check_of_loop0.body gid iter1 check1)
    (iter, check)

/-- [rime_earned::process::check_of]: loop body 2:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.check_of_loop1_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (check : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done check)
  | some p =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v a
    let i ← Array.index_usize a1 p
    let i1 ← lift (IScalar.hcast .U64 i)
    let check1 ← process.stir check i1
    ok (cont (iter1, check1))

/-- [rime_earned::process::check_of]: loop 2:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.check_of_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (check : Std.U64)
  (a : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (iter1, check1) => process.check_of_loop1_loop0.body v a iter1 check1)
    (iter, check)

/-- [rime_earned::process::check_of]: loop body 1:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.check_of_loop1.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (check : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done check)
  | some a =>
    let check1 ←
      process.check_of_loop1_loop0 { start := 0#usize, «end» := 256#usize } v
        check a
    ok (cont (iter1, check1))

/-- [rime_earned::process::check_of]: loop 1:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.check_of_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (check : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, check1) => process.check_of_loop1.body v iter1 check1)
    (iter, check)

/-- [rime_earned::process::check_of]: loop body 4:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.check_of_loop2_loop0.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (check : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done check)
  | some p =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v a
    let i ← Array.index_usize a1 p
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← lift (IScalar.hcast .U64 i1)
    let check1 ← process.stir check i2
    ok (cont (iter1, check1))

/-- [rime_earned::process::check_of]: loop 4:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.check_of_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (check : Std.U64)
  (a : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (iter1, check1) => process.check_of_loop2_loop0.body v a iter1 check1)
    (iter, check)

/-- [rime_earned::process::check_of]: loop body 3:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.check_of_loop2.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (check : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done check)
  | some a =>
    let check1 ←
      process.check_of_loop2_loop0 { start := 0#usize, «end» := 256#usize } v
        check a
    ok (cont (iter1, check1))

/-- [rime_earned::process::check_of]: loop 3:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.check_of_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (check : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, check1) => process.check_of_loop2.body v iter1 check1)
    (iter, check)

/-- [rime_earned::process::check_of]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.check_of
  (set : Std.U64) (gid : Array Std.U8 64#usize) (x : signer.Formed) :
  Result Std.U64
  := do
  let check ← lift (~~~ set)
  let check1 ←
    process.check_of_loop0 { start := 0#usize, «end» := 64#usize } gid check
  let v := x.rest
  let i := alloc.vec.Vec.len v
  let check2 ← process.check_of_loop1 { start := 0#usize, «end» := i } v check1
  let i1 := alloc.vec.Vec.len x.answer
  process.check_of_loop2 { start := 0#usize, «end» := i1 } x.answer check2

/-- [rime_earned::process::{rime_earned::process::Held}::keep]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Held.keep
  (self : process.Held) (set : Std.U64) (x : signer.Formed) (check : Std.U64) :
  Result process.Held
  := do
  let i := alloc.vec.Vec.len self.sets
  if i < process.KEPT
  then
    let i1 := alloc.vec.Vec.len self.sets
    let a := self.checks
    let a1 ← Array.update a i1 check
    let v ← alloc.vec.Vec.push self.sets set
    let v1 ← alloc.vec.Vec.push self.rests x
    ok { self with sets := v, rests := v1, checks := a1 }
  else
    let a := self.checks
    let a1 ← Array.update a self.next check
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.sets self.next
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        signer.Formed) self.rests self.next
    let i1 ← self.next + 1#usize
    let i2 ← i1 % process.KEPT
    let v := index_mut_back set
    let v1 := index_mut_back1 x
    ok { self with sets := v, rests := v1, checks := a1, next := i2 }

/-- [rime_earned::process::{rime_earned::process::Held}::kept]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Held.kept
  (self : process.Held) («at» : Std.Usize) (set : Std.U64)
  (gid : Array Std.U8 64#usize) :
  Result (core.result.Result signer.Formed Abort)
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Formed)
      self.rests «at»
  let x ← signer.Formed.copy f
  let i ← process.check_of set gid x
  let a := self.checks
  let i1 ← Array.index_usize a «at»
  let i2 ← lift (i ^^^ i1)
  let i3 ← core.hint.black_box i2
  let b ← ct.open core.core.marker.CopyBool (i3 = 0#u64)
  if b
  then ok (core.result.Result.Ok x)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::process::{rime_earned::process::Process}::new]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.new
  (machine : Array Std.U8 32#usize) (process1 : Array Std.U8 32#usize) :
  Result process.Process
  := do
  let names := Array.repeat 64#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) names
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice machine)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let names1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) names1
      { start := 32#usize }
  let s4 ← lift (Array.to_slice process1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let names2 := index_mut_back1 s5
  ok
    {
      names := names2,
      made := 0#u64,
      accounts := (alloc.vec.Vec.new (Array Std.U8 32#usize)),
      keys := (alloc.vec.Vec.new process.Held)
    }

/-- [rime_earned::process::{rime_earned::process::Process}::account]: loop body 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.Process.account_loop.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (account : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v a
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 account
    if b
    then ok (cont (iter1, a))
    else ok (cont (iter1, found))

/-- [rime_earned::process::{rime_earned::process::Process}::account]: loop 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.Process.account_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (account : Array Std.U8 32#usize)
  (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => process.Process.account_loop.body v account iter1
      found1)
    (iter, found)

/-- [rime_earned::process::{rime_earned::process::Process}::account]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.account
  (self : process.Process) (account : Array Std.U8 32#usize) :
  Result Std.Usize
  := do
  let found := alloc.vec.Vec.len self.accounts
  let i := alloc.vec.Vec.len self.accounts
  process.Process.account_loop { start := 0#usize, «end» := i } self.accounts
    account found

/-- [rime_earned::process::{rime_earned::process::Process}::key]: loop body 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop_body]
def _root_.rime_earned.process.Process.key_loop.body
  (v : alloc.vec.Vec process.Held) (gid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
        v a
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 h.s.g.gid gid
    if b
    then ok (cont (iter1, a))
    else ok (cont (iter1, found))

/-- [rime_earned::process::{rime_earned::process::Process}::key]: loop 0:
    Source: 'rime-earned/src/process.rs' -/
@[rust_loop]
def _root_.rime_earned.process.Process.key_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec process.Held)
  (gid : Array Std.U8 64#usize) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => process.Process.key_loop.body v gid iter1 found1)
    (iter, found)

/-- [rime_earned::process::{rime_earned::process::Process}::key]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.key
  (self : process.Process) (gid : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  let found := alloc.vec.Vec.len self.keys
  let i := alloc.vec.Vec.len self.keys
  process.Process.key_loop { start := 0#usize, «end» := i } self.keys gid found

/-- [rime_earned::process::{rime_earned::process::Process}::admit]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.admit
  (self : process.Process) (account : Array Std.U8 32#usize) :
  Result process.Process
  := do
  let i ← process.Process.account self account
  let i1 := alloc.vec.Vec.len self.accounts
  if i = i1
  then
    let v ← alloc.vec.Vec.push self.accounts account
    ok { self with accounts := v }
  else ok self

/-- [rime_earned::process::{rime_earned::process::Process}::take_up]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.take_up
  (self : process.Process) (s : signer.Signer) (date : Std.U64) :
  Result (Bool × process.Process)
  := do
  if date = 0#u64
  then ok (false, self)
  else
    let i ← process.Process.key self s.g.gid
    let i1 := alloc.vec.Vec.len self.keys
    if i < i1
    then ok (false, self)
    else
      let a := Array.repeat 64#usize 0#u64
      let checks ←
        capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
      let v ←
        alloc.vec.Vec.push self.keys
          ({
             s,
             date,
             credits := (alloc.vec.Vec.new Std.U64),
             sets := (alloc.vec.Vec.new Std.U64),
             rests := (alloc.vec.Vec.new signer.Formed),
             checks,
             next := 0#usize
           } : process.Held)
      ok (true, { self with keys := v })

/-- [rime_earned::process::{rime_earned::process::Process}::signer]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.signer
  (self : process.Process) (gid : Array Std.U8 64#usize) :
  Result (Option signer.Signer)
  := do
  let a ← process.Process.key self gid
  let i := alloc.vec.Vec.len self.keys
  if a < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
        self.keys a
    ok (some h.s)
  else ok none

/-- [rime_earned::process::{rime_earned::process::Process}::group]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.group
  (self : process.Process) (gid : Array Std.U8 64#usize) :
  Result (Option group.Group)
  := do
  let o ← process.Process.signer self gid
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← signer.Signer.group val
    ok (some g)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      group.Group residual

/-- [rime_earned::process::{rime_earned::process::Process}::credit]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.credit
  (self : process.Process) (gid : Array Std.U8 64#usize)
  (account : Array Std.U8 32#usize) :
  Result Std.U64
  := do
  let a ← process.Process.key self gid
  let b ← process.Process.account self account
  let i := alloc.vec.Vec.len self.keys
  if a < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
        self.keys a
    let i1 := alloc.vec.Vec.len h.credits
    if b < i1
    then
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          process.Held) self.keys a
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        h1.credits b
    else ok 0#u64
  else ok 0#u64

/-- [rime_earned::process::{rime_earned::process::Process}::seat_at]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.seat_at
  (self : process.Process) (a : Std.Usize) :
  Result (Array Std.U8 74#usize)
  := do
  let out := Array.repeat 74#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := process.NAMES }
  let s1 ← lift (Array.to_slice self.names)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let i ← process.NAMES + 8#usize
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out1
      { start := process.NAMES, «end» := i }
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
      self.keys a
  let a1 ← lift (core.num.U64.to_le_bytes h.date)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let out2 := index_mut_back1 s5
  let i1 ← process.NAMES + 8#usize
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out2
      { start := i1 }
  let h1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
      self.keys a
  let a2 ← lift (core.num.U16.to_le_bytes h1.s.i)
  let s7 ← lift (Array.to_slice a2)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  ok (index_mut_back2 s8)

/-- [rime_earned::process::{rime_earned::process::Process}::seat]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.seat
  (self : process.Process) (gid : Array Std.U8 64#usize) :
  Result (core.result.Result (Array Std.U8 74#usize) Abort)
  := do
  let a ← process.Process.key self gid
  let i := alloc.vec.Vec.len self.keys
  if a < i
  then let a1 ← process.Process.seat_at self a
       ok (core.result.Result.Ok a1)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::process::{rime_earned::process::Process}::home]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.home
  (self : process.Process) (seat : Array Std.U8 74#usize)
  (gid : Array Std.U8 64#usize) (account : Array Std.U8 32#usize) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← process.Process.seat self gid
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 seat val
    if b
    then
      let i ← process.Process.account self account
      let i1 := alloc.vec.Vec.len self.accounts
      if i < i1
      then
        let a ← process.Process.key self gid
        let h ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            process.Held) self.keys a
        let a1 ← core.hint.black_box h.s.g.gid
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 gid
        if b1
        then ok (core.result.Result.Ok h.s)
        else ok (core.result.Result.Err Abort.Fault)
      else ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

/-- [rime_earned::process::{rime_earned::process::Process}::stamp]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.stamp
  (self : process.Process) (gid : Array Std.U8 64#usize)
  (account : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × process.Process)
  := do
  let a ← process.Process.key self gid
  let i := alloc.vec.Vec.len self.keys
  if a = i
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i1 ← process.Process.account self account
    let i2 := alloc.vec.Vec.len self.accounts
    if i1 = i2
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let a1 ← lift (core.num.U64.to_le_bytes self.made)
      let s ← lift (Array.to_slice a1)
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          process.Held) self.keys a
      let a2 ← lift (core.num.U64.to_le_bytes h.date)
      let s1 ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      let s2 ← lift (Array.to_slice self.names)
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
      let i3 ← lift (core.num.U64.wrapping_add self.made 1#u64)
      ok (core.result.Result.Ok out2, { self with made := i3 })

/-- [rime_earned::process::{rime_earned::process::Process}::formed]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.formed
  (self : process.Process) (gid : Array Std.U8 64#usize) (set : Std.U64) :
  Result ((core.result.Result signer.Formed Abort) × process.Process)
  := do
  let a ← process.Process.key self gid
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
      self.keys a
  let s := alloc.vec.Vec.deref h.sets
  let «at» ← process.place_of s set
  let h1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
      self.keys a
  let i := alloc.vec.Vec.len h1.sets
  if «at» < i
  then
    let h2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
        self.keys a
    let r ← process.Held.kept h2 «at» set gid
    ok (r, self)
  else
    let h2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
        self.keys a
    let r ← signer.Signer.form h2.s set
    match r with
    | core.result.Result.Ok x =>
      let h3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          process.Held) self.keys a
      let a1 ← core.hint.black_box h3.s.g.gid
      let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 gid
      if b
      then ok (core.result.Result.Err Abort.Fault, self)
      else
        let (h4, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            process.Held) self.keys a
        let f ← signer.Formed.copy x
        let i1 ← process.check_of set gid x
        let h5 ← process.Held.keep h4 set f i1
        let v := index_mut_back h5
        ok (r, { self with keys := v })
    | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Fault, self)

/-- [rime_earned::process::{rime_earned::process::Process}::set]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.set
  (self : process.Process) (gid : Array Std.U8 64#usize)
  (account : Array Std.U8 32#usize) (credit : Std.U64) :
  Result process.Process
  := do
  let a ← process.Process.key self gid
  let b ← process.Process.account self account
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
      self.keys a
  let i := alloc.vec.Vec.len h.credits
  let v ←
    if i <= b
    then
      do
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          process.Held) self.keys a
      let i1 ← b + 1#usize
      let v1 ← alloc.vec.Vec.resize core.clone.CloneU64 h1.credits i1 0#u64
      ok (index_mut_back { h1 with credits := v1 })
    else ok self.keys
  let (h1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      process.Held) v a
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
      h1.credits b
  let v1 := index_mut_back1 credit
  let v2 := index_mut_back { h1 with credits := v1 }
  ok { self with keys := v2 }

/-- [rime_earned::process::{rime_earned::process::Process}::raise]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.raise
  (self : process.Process) (gid : Array Std.U8 64#usize)
  (account : Array Std.U8 32#usize) :
  Result process.Process
  := do
  let i ← process.Process.key self gid
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
      self.keys i
  let i1 ← process.Process.credit self gid account
  let i2 ← lift (UScalar.cast .U64 h.s.g.row.k)
  let up ← i1 + i2
  if up < h.s.g.row.ceiling
  then process.Process.set self gid account up
  else process.Process.set self gid account h.s.g.row.ceiling

/-- [rime_earned::process::{rime_earned::process::Process}::covers]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.covers
  (self : process.Process) (gid : Array Std.U8 64#usize)
  (account : Array Std.U8 32#usize) (n : Std.Usize) :
  Result Bool
  := do
  let a ← process.Process.key self gid
  let i := alloc.vec.Vec.len self.keys
  if a = i
  then ok true
  else
    let i1 ← lift (UScalar.cast .U128 n)
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
        self.keys a
    let i2 ← lift (core.convert.num.FromU128U64.from h.s.g.row.price)
    let i3 ← i1 * i2
    let i4 ← process.Process.credit self gid account
    let i5 ← lift (core.convert.num.FromU128U64.from i4)
    ok (i3 <= i5)

/-- [rime_earned::process::{rime_earned::process::Process}::charge]:
    Source: 'rime-earned/src/process.rs' -/
def _root_.rime_earned.process.Process.charge
  (self : process.Process) (gid : Array Std.U8 64#usize)
  (account : Array Std.U8 32#usize) (n : Std.Usize) :
  Result process.Process
  := do
  let i ← process.Process.key self gid
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held)
      self.keys i
  let i1 ← process.Process.credit self gid account
  let i2 ← lift (UScalar.cast .U64 n)
  let i3 ← i2 * h.s.g.row.price
  let i4 ← i1 - i3
  process.Process.set self gid account i4

end rime_earned
