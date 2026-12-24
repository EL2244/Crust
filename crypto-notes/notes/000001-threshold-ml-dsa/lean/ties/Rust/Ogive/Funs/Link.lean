-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Signer
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::link::{ogive::link::Link}::stream]:
    Source: 'ogive/src/link.rs' -/
def _root_.ogive.link.Link.stream
  (self : link.Link) («name» : Slice Std.U8) : Result frame.Framed := do
  let f ← frame.h self.form «name»
  let a := self.key
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s
  let s1 ← lift (Array.to_slice self.pid)
  let f2 ← frame.Framed.part f1 s1
  frame.Framed.word f2 self.set

/-- [ogive::link::partners]:
    Source: 'ogive/src/link.rs' -/
def _root_.ogive.link.partners
  (form : params.Form) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      form params.Form.Three
  if b
  then
    let i ← lift («at» ^^^ 1#usize)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.Usize
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  else
    let i ← «at» + 1#usize
    let x ← i % 3#usize
    let i1 ← «at» + 2#usize
    let y ← i1 % 3#usize
    let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y
    let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize x y
    let y1 ←
      lift (Std.Array.to_slice (Array.make 2#usize [ i2, i3 ] : Array Std.Usize
        2#usize))
    ok (alloc.slice.Slice.into_vec y1)

/-- [ogive::link::places]:
    Source: 'ogive/src/link.rs' -/
def _root_.ogive.link.places
  (terms : describe.Terms) (s : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let b ←
    params.Form.Insts.CoreCmpPartialEqForm.eq terms.form params.Form.Three
  if b
  then sets.members s
  else
    let i ← lift (s &&& terms.team)
    let out ← sets.members i
    let i1 ← lift (~~~ terms.team)
    let i2 ← lift (s &&& i1)
    let v ← sets.members i2
    let s1 := alloc.vec.Vec.deref v
    alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s1

/-- [ogive::link::place_of]: loop body 0:
    Source: 'ogive/src/link.rs' -/
@[rust_loop_body]
def _root_.ogive.link.place_of_loop.body
  (places : Slice Std.U16) (i : Std.U16) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i1 ← Slice.index_usize places «at»
  if i1 != i
  then let at1 ← «at» + 1#usize
       ok (cont at1)
  else ok (done «at»)

/-- [ogive::link::place_of]: loop 0:
    Source: 'ogive/src/link.rs' -/
@[rust_loop]
def _root_.ogive.link.place_of_loop
  (places : Slice Std.U16) (i : Std.U16) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => link.place_of_loop.body places i at1)
    «at»

/-- [ogive::link::place_of]:
    Source: 'ogive/src/link.rs' -/
@[reducible]
def _root_.ogive.link.place_of
  (places : Slice Std.U16) (i : Std.U16) : Result Std.Usize := do
  link.place_of_loop places i 0#usize

/-- [ogive::link::{ogive::link::Link}::new]:
    Source: 'ogive/src/link.rs' -/
def _root_.ogive.link.Link.new
  (s : signer.Signer) (l : Std.U16) (pid : Array Std.U8 64#usize) :
  Result link.Link
  := do
  let a ← signer.Signer.key s l
  let key ← frame.f 32#usize a frame.POOL 0#u32 pid
  let i ← sets.only s.i
  let i1 ← sets.only l
  let i2 ← lift (i ||| i1)
  ok { form := s.g.terms.form, key, pid, set := i2 }

end ogive
