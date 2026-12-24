-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Bit<W>}::clone]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Bit.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : gates.Bit W) :
  Result (gates.Bit W)
  := do
  match self with
  | gates.Bit.Zero => ok gates.Bit.Zero
  | gates.Bit.One => ok gates.Bit.One
  | gates.Bit.Is __self_0 =>
    let t ← corecloneCloneInst.clone __self_0
    ok (gates.Bit.Is t)

/-- Trait implementation: [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Bit<W>}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Bit.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (gates.Bit W) := {
  clone := gates.Bit.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- [yedoma::gates::constant]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.constant (W : Type) (one : Bool) : Result (gates.Bit W) := do
  if one
  then ok gates.Bit.One
  else ok gates.Bit.Zero

/-- [yedoma::gates::ready]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.ready
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : gates.Bit Clause0_Wire) :
  Result Std.Usize
  := do
  match a with
  | gates.Bit.Zero => ok 0#usize
  | gates.Bit.One => ok 0#usize
  | gates.Bit.Is w => GatesInst.ready c w

/-- [yedoma::gates::wire]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.wire
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : gates.Bit Clause0_Wire) (count1 : Std.Usize) :
  Result (Clause0_Wire × C)
  := do
  match a with
  | gates.Bit.Zero => GatesInst.zeros c count1
  | gates.Bit.One =>
    let (zeros, c1) ← GatesInst.zeros c count1
    GatesInst.not c1 zeros
  | gates.Bit.Is w => ok (w, c)

/-- [yedoma::gates::wires]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.wires_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (digits : Slice (gates.Bit Clause0_Wire)) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Wire)) ((alloc.vec.Vec Clause0_Wire) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let b ← Slice.index_usize digits i
    let (t, c1) ← gates.wire GatesInst c b count1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, c1, out1))

/-- [yedoma::gates::wires]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.wires_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (digits : Slice (gates.Bit Clause0_Wire)) (count1 : Std.Usize)
  (out : alloc.vec.Vec Clause0_Wire) :
  Result ((alloc.vec.Vec Clause0_Wire) × C)
  := do
  loop
    (fun (iter1, c1, out1) => gates.wires_loop.body GatesInst digits count1
      iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::gates::wires]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.wires
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (digits : Slice (gates.Bit Clause0_Wire)) (count1 : Std.Usize) :
  Result ((alloc.vec.Vec Clause0_Wire) × C)
  := do
  let i := Slice.len digits
  let out := alloc.vec.Vec.with_capacity Clause0_Wire i
  let i1 := Slice.len digits
  gates.wires_loop GatesInst { start := 0#usize, «end» := i1 } c digits count1
    out

/-- [yedoma::gates::joins]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.joins
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (sum : Option Clause0_Wire)
  (a : gates.Bit Clause0_Wire) :
  Result ((Option Clause0_Wire) × C)
  := do
  match a with
  | gates.Bit.Zero => ok (sum, c)
  | gates.Bit.One => ok (sum, c)
  | gates.Bit.Is w =>
    match sum with
    | none => ok (some w, c)
    | some x => let (t, c1) ← GatesInst.xor c x w
                ok (some t, c1)

/-- [yedoma::gates::xor]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.xor_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (list : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C) (sum : Option Clause0_Wire)
  (flip : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (Option
    Clause0_Wire) × Bool) (C × (Option Clause0_Wire) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, sum, flip))
  | some i =>
    let a ← Slice.index_usize list i
    let (sum1, c1) ← gates.joins GatesInst c sum a
    let b : Bool ←
      match a with
      | gates.Bit.Zero => ok false
      | gates.Bit.One => ok true
      | gates.Bit.Is _ => ok false
    ok (cont (iter1, c1, sum1, flip ^^ b))

/-- [yedoma::gates::xor]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.xor_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) (sum : Option Clause0_Wire)
  (flip : Bool) :
  Result (C × (Option Clause0_Wire) × Bool)
  := do
  loop
    (fun (iter1, c1, sum1, flip1) => gates.xor_loop.body GatesInst list iter1
      c1 sum1 flip1)
    (iter, c, sum, flip)

/-- [yedoma::gates::xor]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.xor
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let i := Slice.len list
  let (c1, sum, flip) ←
    gates.xor_loop GatesInst { start := 0#usize, «end» := i } c list none false
  match sum with
  | none => if flip
            then ok (gates.Bit.One, c1)
            else ok (gates.Bit.Zero, c1)
  | some w =>
    if flip
    then let (t, c2) ← GatesInst.not c1 w
         ok (gates.Bit.Is t, c2)
    else ok (gates.Bit.Is w, c1)

/-- [yedoma::gates::no]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.no
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : gates.Bit Clause0_Wire) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ a, gates.Bit.One ]))
  gates.xor GatesInst c s

/-- [yedoma::gates::term]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.term
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (a : gates.Bit W)
  (b : gates.Bit W) (plain : alloc.vec.Vec (gates.Bit W))
  (products : alloc.vec.Vec (W × W)) :
  Result ((alloc.vec.Vec (gates.Bit W)) × (alloc.vec.Vec (W × W)))
  := do
  match a with
  | gates.Bit.Zero => ok (plain, products)
  | gates.Bit.One =>
    let plain1 ← alloc.vec.Vec.push plain b
    ok (plain1, products)
  | gates.Bit.Is x =>
    match b with
    | gates.Bit.Zero => ok (plain, products)
    | gates.Bit.One =>
      let plain1 ← alloc.vec.Vec.push plain a
      ok (plain1, products)
    | gates.Bit.Is y =>
      let products1 ← alloc.vec.Vec.push products (x, y)
      ok (plain, products1)

/-- [yedoma::gates::terms]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.terms_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (pairs : Slice ((gates.Bit W) × (gates.Bit W)))
  (iter : core.ops.range.Range Std.Usize) (plain : alloc.vec.Vec (gates.Bit W))
  (products : alloc.vec.Vec (W × W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (gates.Bit W)) × (alloc.vec.Vec (W × W))) ((alloc.vec.Vec (gates.Bit W)) ×
    (alloc.vec.Vec (W × W))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plain, products))
  | some i =>
    let (b, _) ← Slice.index_usize pairs i
    let (_, b1) ← Slice.index_usize pairs i
    let (plain1, products1) ← gates.term coremarkerCopyInst b b1 plain products
    ok (cont (iter1, plain1, products1))

/-- [yedoma::gates::terms]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.terms_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice ((gates.Bit W) × (gates.Bit W)))
  (plain : alloc.vec.Vec (gates.Bit W)) (products : alloc.vec.Vec (W × W)) :
  Result ((alloc.vec.Vec (gates.Bit W)) × (alloc.vec.Vec (W × W)))
  := do
  loop
    (fun (iter1, plain1, products1) => gates.terms_loop.body coremarkerCopyInst
      pairs iter1 plain1 products1)
    (iter, plain, products)

/-- [yedoma::gates::terms]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.terms
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (pairs : Slice ((gates.Bit W) × (gates.Bit W)))
  (linear : Slice (gates.Bit W)) :
  Result ((alloc.vec.Vec (gates.Bit W)) × (alloc.vec.Vec (W × W)))
  := do
  let plain ←
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone
      coremarkerCopyInst.cloneInst) linear
  let i := Slice.len pairs
  gates.terms_loop coremarkerCopyInst { start := 0#usize, «end» := i } pairs
    plain (alloc.vec.Vec.new (W × W))

/-- [yedoma::gates::place]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.place
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (pairs : Slice ((gates.Bit Clause0_Wire) × (gates.Bit Clause0_Wire)))
  (linear : Slice (gates.Bit Clause0_Wire)) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let (plain, products) ← gates.terms GatesInst.coremarkerCopyInst pairs linear
  let s := alloc.vec.Vec.deref plain
  let (sum, c1) ← gates.xor GatesInst c s
  let b ← alloc.vec.Vec.is_empty Global products
  if b
  then ok (sum, c1)
  else
    match sum with
    | gates.Bit.Zero =>
      let (t, c2) ← GatesInst.keep c1 products none
      ok (gates.Bit.Is t, c2)
    | gates.Bit.One =>
      let (kept, c2) ← GatesInst.keep c1 products none
      let (t, c3) ← GatesInst.not c2 kept
      ok (gates.Bit.Is t, c3)
    | gates.Bit.Is w =>
      let (t, c2) ← GatesInst.keep c1 products (some w)
      ok (gates.Bit.Is t, c2)

/-- [yedoma::gates::mul]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.mul
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : gates.Bit Clause0_Wire) (b : gates.Bit Clause0_Wire) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ (a, b) ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty (gates.Bit Clause0_Wire)))
  gates.place GatesInst c s s1

/-- [yedoma::gates::first]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.first_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) list i
    let i1 ← gates.ready GatesInst c b
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) list «at»
    let i2 ← gates.ready GatesInst c b1
    if i1 < i2
    then ok (cont (iter1, i))
    else ok (cont (iter1, «at»))

/-- [yedoma::gates::first]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.first_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : alloc.vec.Vec (gates.Bit Clause0_Wire)) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => gates.first_loop.body GatesInst c list iter1 at1)
    (iter, «at»)

/-- [yedoma::gates::first]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.first
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result ((gates.Bit Clause0_Wire) × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  let i := alloc.vec.Vec.len list
  let «at» ←
    gates.first_loop GatesInst { start := 1#usize, «end» := i } c list 0#usize
  alloc.vec.Vec.remove Global list «at»

/-- [yedoma::gates::every]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.every_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (left : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))) (C ×
    (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let i := alloc.vec.Vec.len left
  if i > 1#usize
  then
    let (a, left1) ← gates.first GatesInst c left
    let (b, left2) ← gates.first GatesInst c left1
    let (b1, c1) ← gates.mul GatesInst c a b
    let left3 ← alloc.vec.Vec.push left2 b1
    ok (cont (c1, left3))
  else ok (done (c, left))

/-- [yedoma::gates::every]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.every_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (left : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (c1, left1) => gates.every_loop.body GatesInst c1 left1)
    (c, left)

/-- [yedoma::gates::every]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.every
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let left ←
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone
      GatesInst.coremarkerCopyInst.cloneInst) list
  let (c1, left1) ← gates.every_loop GatesInst c left
  let b ← alloc.vec.Vec.is_empty Global left1
  if b
  then ok (gates.Bit.One, c1)
  else
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) left1 0#usize
    ok (b1, c1)

/-- [yedoma::gates::equal]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.equal_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (list : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (same : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, same))
  | some i =>
    let i1 ← i - 1#usize
    let b ← Slice.index_usize list i1
    let b1 ← Slice.index_usize list i
    let s ← lift (Array.to_slice (Array.make 3#usize [ b, b1, gates.Bit.One ]))
    let (b2, c1) ← gates.xor GatesInst c s
    let same1 ← alloc.vec.Vec.push same b2
    ok (cont (iter1, c1, same1))

/-- [yedoma::gates::equal]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.equal_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : Slice (gates.Bit Clause0_Wire))
  (same : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, same1) => gates.equal_loop.body GatesInst list iter1 c1
      same1)
    (iter, c, same)

/-- [yedoma::gates::equal]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.equal
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let i := Slice.len list
  let (c1, same) ←
    gates.equal_loop GatesInst { start := 1#usize, «end» := i } c list
      (alloc.vec.Vec.new (gates.Bit Clause0_Wire))
  let s := alloc.vec.Vec.deref same
  gates.every GatesInst c1 s

/-- [yedoma::gates::{impl core::cmp::PartialEq<yedoma::gates::Top> for yedoma::gates::Top}::eq]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Top.Insts.CoreCmpPartialEqTop.eq
  (self : gates.Top) (other : gates.Top) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [yedoma::gates::{impl core::cmp::PartialEq<yedoma::gates::Top> for yedoma::gates::Top}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
impl_def gates.Top.Insts.CoreCmpPartialEqTop : core.cmp.PartialEq gates.Top
  gates.Top := {
  eq := gates.Top.Insts.CoreCmpPartialEqTop.eq
  ne := core.cmp.PartialEq.ne.trait_default gates.Top.Insts.CoreCmpPartialEqTop
}

/-- [yedoma::gates::sift]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.sift_loop.body
  {W : Type} (columns : Slice (alloc.vec.Vec (gates.Bit W))) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (live : alloc.vec.Vec (gates.Bit W))
  (ones : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (gates.Bit W)) × Std.Usize) ((alloc.vec.Vec (gates.Bit W)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (live, ones))
  | some k =>
    let v ← Slice.index_usize columns i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit W))
        v k
    match a with
    | gates.Bit.Zero => ok (cont (iter1, live, ones))
    | gates.Bit.One =>
      let ones1 ← ones + 1#usize
      ok (cont (iter1, live, ones1))
    | gates.Bit.Is _ =>
      let live1 ← alloc.vec.Vec.push live a
      ok (cont (iter1, live1, ones))

/-- [yedoma::gates::sift]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.sift_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (alloc.vec.Vec (gates.Bit W))) (i : Std.Usize)
  (live : alloc.vec.Vec (gates.Bit W)) (ones : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit W)) × Std.Usize)
  := do
  loop
    (fun (iter1, live1, ones1) => gates.sift_loop.body columns i iter1 live1
      ones1)
    (iter, live, ones)

/-- [yedoma::gates::sift]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.sift
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (columns : Slice (alloc.vec.Vec (gates.Bit W))) (i : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit W)) × Std.Usize)
  := do
  let i1 := Slice.len columns
  let count1 ←
    if i < i1
    then do
         let v ← Slice.index_usize columns i
         ok (alloc.vec.Vec.len v)
    else ok 0#usize
  gates.sift_loop { start := 0#usize, «end» := count1 } columns i
    (alloc.vec.Vec.new (gates.Bit W)) 0#usize

/-- [yedoma::gates::next]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.next
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (constant : gates.Bit Clause0_Wire) :
  Result ((gates.Bit Clause0_Wire) × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  let b ← alloc.vec.Vec.is_empty Global list
  if b
  then ok (constant, list)
  else gates.first GatesInst c list

/-- [yedoma::gates::joined]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.joined_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (run : gates.Bit Clause0_Wire)
  (pairs : alloc.vec.Vec ((gates.Bit Clause0_Wire) × (gates.Bit Clause0_Wire)))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × (gates.Bit Clause0_Wire) × (alloc.vec.Vec
    ((gates.Bit Clause0_Wire) × (gates.Bit Clause0_Wire)))) (C × (gates.Bit
    Clause0_Wire) × (alloc.vec.Vec ((gates.Bit Clause0_Wire) × (gates.Bit
    Clause0_Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, run, pairs))
  | some _ =>
    let (x, here1) ← gates.next GatesInst c here gates.Bit.One
    let pairs1 ← alloc.vec.Vec.push pairs (x, run)
    let s ← lift (Array.to_slice (Array.make 2#usize [ run, x ]))
    let (run1, c1) ← gates.xor GatesInst c s
    ok (cont (iter1, c1, here1, run1, pairs1))

/-- [yedoma::gates::joined]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.joined_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (run : gates.Bit Clause0_Wire)
  (pairs : alloc.vec.Vec ((gates.Bit Clause0_Wire) × (gates.Bit Clause0_Wire)))
  :
  Result (C × (gates.Bit Clause0_Wire) × (alloc.vec.Vec ((gates.Bit
    Clause0_Wire) × (gates.Bit Clause0_Wire))))
  := do
  loop
    (fun (iter1, c1, here1, run1, pairs1) => gates.joined_loop.body GatesInst
      iter1 c1 here1 run1 pairs1)
    (iter, c, here, run, pairs)

/-- [yedoma::gates::joined]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.joined
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire)) (size : Std.Usize) :
  Result (((gates.Bit Clause0_Wire) × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
    × C)
  := do
  let (c1, run, pairs) ←
    gates.joined_loop GatesInst { start := 0#usize, «end» := size } c here
      gates.Bit.Zero (alloc.vec.Vec.new ((gates.Bit Clause0_Wire) × (gates.Bit
      Clause0_Wire)))
  let s := alloc.vec.Vec.deref pairs
  let s1 ← lift (Array.to_slice (Std.Array.empty (gates.Bit Clause0_Wire)))
  let (carry, c2) ← gates.place GatesInst c1 s s1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ carry ] : Array (gates.Bit
      Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok ((run, ret), c2)

/-- [yedoma::gates::adder]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.adder
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (up : alloc.vec.Vec (gates.Bit Clause0_Wire)) (one : Bool) :
  Result (Bool × C × (alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)))
  := do
  let (x, here1) ← gates.first GatesInst c here
  let (y, here2) ← gates.first GatesInst c here1
  let left_over : Bool ←
    if one
    then do
         let b ← alloc.vec.Vec.is_empty Global here2
         ok (¬ b)
    else ok false
  let b ← gates.constant Clause0_Wire one
  let (z, here3) ← gates.next GatesInst c here2 b
  let s ← lift (Array.to_slice (Array.make 2#usize [ x, z ]))
  let (left, c1) ← gates.xor GatesInst c s
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ y, z ]))
  let (right, c2) ← gates.xor GatesInst c1 s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ (left, right) ]))
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ z ]))
  let (b1, c3) ← gates.place GatesInst c2 s2 s3
  let up1 ← alloc.vec.Vec.push up b1
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ left, y ]))
  let (b2, c4) ← gates.xor GatesInst c3 s4
  let here4 ← alloc.vec.Vec.push here3 b2
  ok (left_over, c4, here4, up1)

/-- [yedoma::gates::adders]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.adders_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire)) (one : Bool)
  (up : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)) × Bool ×
    (alloc.vec.Vec (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit
    Clause0_Wire)) × Bool × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let i := alloc.vec.Vec.len here
  if i > 1#usize
  then
    let (one1, c1, here1, up1) ← gates.adder GatesInst c here up one
    ok (cont (c1, here1, one1, up1))
  else ok (done (c, here, one, up))

/-- [yedoma::gates::adders]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.adders_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire)) (one : Bool)
  (up : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)) × Bool × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (c1, here1, one1, up1) => gates.adders_loop.body GatesInst c1 here1
      one1 up1)
    (c, here, one, up)

/-- [yedoma::gates::adders]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.adders
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire)) (one : Bool) :
  Result (((gates.Bit Clause0_Wire) × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
    × C)
  := do
  let (c1, here1, one1, up) ←
    gates.adders_loop GatesInst c here one (alloc.vec.Vec.new (gates.Bit
      Clause0_Wire))
  let b ← alloc.vec.Vec.is_empty Global here1
  if b
  then let b1 ← gates.constant Clause0_Wire one1
       ok ((b1, up), c1)
  else
    if one1
    then
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
          Clause0_Wire)) here1 0#usize
      let up1 ← alloc.vec.Vec.push up b1
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
          Clause0_Wire)) here1 0#usize
      let (b3, c2) ← gates.no GatesInst c1 b2
      ok ((b3, up1), c2)
    else
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
          Clause0_Wire)) here1 0#usize
      ok ((b1, up), c1)

/-- [yedoma::gates::column]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.column
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (here : alloc.vec.Vec (gates.Bit Clause0_Wire)) (one : Bool)
  (left : Std.Usize) (top : gates.Top) :
  Result (((gates.Bit Clause0_Wire) × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
    × C)
  := do
  let i := alloc.vec.Vec.len here
  let i1 ← lift (UScalar.cast_fromBool .Usize one)
  let size ← i + i1
  if left = 1#usize
  then
    let b ←
      core.cmp.PartialEq.ne.trait_default gates.Top.Insts.CoreCmpPartialEqTop
        top gates.Top.Spilled
    if b
    then
      let b1 ←
        core.cmp.PartialEq.ne.trait_default gates.Top.Insts.CoreCmpPartialEqTop
          top gates.Top.Whole
      if b1
      then ok ()
      else massert (size <= 2#usize)
      let b2 ← gates.constant Clause0_Wire one
      let here1 ← alloc.vec.Vec.push here b2
      let s := alloc.vec.Vec.deref here1
      let (b3, c1) ← gates.xor GatesInst c s
      ok ((b3, alloc.vec.Vec.new (gates.Bit Clause0_Wire)), c1)
    else
      if left = 2#usize
      then
        let b1 ← gates.Top.Insts.CoreCmpPartialEqTop.eq top gates.Top.Joined
        if b1
        then
          if size > 3#usize
          then gates.joined GatesInst c here size
          else gates.adders GatesInst c here one
        else gates.adders GatesInst c here one
      else gates.adders GatesInst c here one
  else
    if left = 2#usize
    then
      let b ← gates.Top.Insts.CoreCmpPartialEqTop.eq top gates.Top.Joined
      if b
      then
        if size > 3#usize
        then gates.joined GatesInst c here size
        else gates.adders GatesInst c here one
      else gates.adders GatesInst c here one
    else gates.adders GatesInst c here one

/-- [yedoma::gates::add]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.add_loop0.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (columns : Slice (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  (width : Std.Usize) (top : gates.Top) (iter : core.ops.range.Range Std.Usize)
  (c : C) (out : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (up : alloc.vec.Vec (gates.Bit Clause0_Wire)) (ones : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit Clause0_Wire)) ×
    Std.Usize) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out, up, ones))
  | some i =>
    let (here, count1) ← gates.sift GatesInst.coremarkerCopyInst columns i
    let s := alloc.vec.Vec.deref up
    let here1 ←
      alloc.vec.Vec.extend_from_slice (gates.Bit.Insts.CoreCloneClone
        GatesInst.coremarkerCopyInst.cloneInst) here s
    let i1 ← ones / 2#usize
    let ones1 ← i1 + count1
    let i2 ← ones1 % 2#usize
    let i3 ← width - i
    let ((digit, carries), c1) ←
      gates.column GatesInst c here1 (i2 = 1#usize) i3 top
    let out1 ← alloc.vec.Vec.push out digit
    ok (cont (iter1, c1, out1, carries, ones1))

/-- [yedoma::gates::add]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.add_loop0
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (columns : Slice (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  (width : Std.Usize) (top : gates.Top)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (up : alloc.vec.Vec (gates.Bit Clause0_Wire)) (ones : Std.Usize) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × Std.Usize)
  := do
  loop
    (fun (iter1, c1, out1, up1, ones1) => gates.add_loop0.body GatesInst
      columns width top iter1 c1 out1 up1 ones1)
    (iter, c, out, up, ones)

/-- [yedoma::gates::add]: loop body 1:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.add_loop1.body
  {Clause0_Wire : Type} (iter : core.ops.range.Range Std.Usize)
  (up : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done up)
  | some _ =>
    let up1 ← alloc.vec.Vec.push up gates.Bit.One
    ok (cont (iter1, up1))

/-- [yedoma::gates::add]: loop 1:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.add_loop1
  {Clause0_Wire : Type} (iter : core.ops.range.Range Std.Usize)
  (up : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (alloc.vec.Vec (gates.Bit Clause0_Wire))
  := do
  loop
    (fun (iter1, up1) => gates.add_loop1.body iter1 up1)
    (iter, up)

/-- [yedoma::gates::add]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.add
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (columns : Slice (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  (width : Std.Usize) (top : gates.Top) :
  Result (((alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit
    Clause0_Wire))) × C)
  := do
  let (c1, out, up, ones) ←
    gates.add_loop0 GatesInst { start := 0#usize, «end» := width } c columns
      width top (alloc.vec.Vec.new (gates.Bit Clause0_Wire)) (alloc.vec.Vec.new
      (gates.Bit Clause0_Wire)) 0#usize
  let i ← ones / 2#usize
  let up1 ← gates.add_loop1 { start := 0#usize, «end» := i } up
  ok ((out, up1), c1)

/-- [yedoma::gates::crossed]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.crossed_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (a : Std.Usize)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (x : gates.Bit Clause0_Wire)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : Slice (gates.Bit Clause0_Wire))
  (column : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (Slice (gates.Bit
    Clause0_Wire)) × (alloc.vec.Vec (gates.Bit Clause0_Wire))) (C × (Slice
    (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out, column))
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) v b
    let (entry, c1) ← gates.mul GatesInst c x b1
    let i ← b * size
    let i1 ← i + a
    let s ← Slice.update out i1 entry
    let column1 ← alloc.vec.Vec.push column entry
    ok (cont (iter1, c1, s, column1))

/-- [yedoma::gates::crossed]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.crossed_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : Slice (gates.Bit Clause0_Wire)) (a : Std.Usize)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (x : gates.Bit Clause0_Wire)
  (size : Std.Usize) (column : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (Slice (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit
    Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, out1, column1) => gates.crossed_loop.body GatesInst a v x
      size iter1 c1 out1 column1)
    (iter, c, out, column)

/-- [yedoma::gates::crossed]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.crossed
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (out : Slice (gates.Bit Clause0_Wire)) (a : Std.Usize)
  (halves : gates.Halves Clause0_Wire) :
  Result (C × (Slice (gates.Bit Clause0_Wire)))
  := do
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) halves.low a
  let size := alloc.vec.Vec.len halves.low
  let (b, c1) ← gates.mul GatesInst c halves.root x
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ b ] : Array (gates.Bit
      Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := alloc.vec.Vec.len halves.high
  let (c2, out1, column) ←
    gates.crossed_loop GatesInst { start := 1#usize, «end» := i } c1 out a
      halves.high x size ret
  let s := alloc.vec.Vec.deref column
  let (b1, c3) ← gates.xor GatesInst c2 s
  let out2 ← Slice.update out1 a b1
  ok (c3, out2)

/-- [yedoma::gates::cross]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.cross_loop0.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (v1 : alloc.vec.Vec (gates.Bit Clause0_Wire)) (b : gates.Bit Clause0_Wire)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some a =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (c1, s1) ←
      gates.crossed GatesInst c s a { low := v, high := v1, root := b }
    let out1 := deref_mut_back s1
    ok (cont (iter1, c1, out1))

/-- [yedoma::gates::cross]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.cross_loop0
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (v1 : alloc.vec.Vec (gates.Bit Clause0_Wire)) (b : gates.Bit Clause0_Wire)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, out1) => gates.cross_loop0.body GatesInst v v1 b iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::gates::cross]: loop body 1:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.cross_loop1.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) v b
    let i ← b * size
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) out i
    let out1 := index_mut_back b1
    let i1 ← b * size
    let i2 ← b + 1#usize
    let i3 ← i2 * size
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        (gates.Bit Clause0_Wire)) out1 { start := i1, «end» := i3 }
    let (b2, c1) ← gates.xor GatesInst c s
    let i4 ← b * size
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) out1 i4
    let out2 := index_mut_back1 b2
    ok (cont (iter1, c1, out2))

/-- [yedoma::gates::cross]: loop 1:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.cross_loop1
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (v : alloc.vec.Vec (gates.Bit Clause0_Wire)) (size : Std.Usize)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => gates.cross_loop1.body GatesInst v size iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::gates::cross]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.cross
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (halves : gates.Halves Clause0_Wire) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let size := alloc.vec.Vec.len halves.low
  let i := alloc.vec.Vec.len halves.high
  let i1 ← size * i
  let out ←
    alloc.vec.from_elem (gates.Bit.Insts.CoreCloneClone
      GatesInst.coremarkerCopyInst.cloneInst) gates.Bit.Zero i1
  let (c1, out1) ←
    gates.cross_loop0 GatesInst { start := 1#usize, «end» := size } c
      halves.low halves.high halves.root out
  let i2 := alloc.vec.Vec.len halves.high
  gates.cross_loop1 GatesInst { start := 0#usize, «end» := i2 } c1 halves.high
    size out1

/-- [yedoma::gates::onehot]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.onehot
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (GatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (bits : Slice (gates.Bit Clause0_Wire)) (root : gates.Bit Clause0_Wire) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let b ← core.slice.Slice.is_empty bits
  if b
  then
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ root ] : Array (gates.Bit
        Clause0_Wire) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (ret, c)
  else
    let i := Slice.len bits
    if i = 1#usize
    then
      let b1 ← Slice.index_usize bits 0#usize
      let (x, c1) ← gates.mul GatesInst c root b1
      let s ← lift (Array.to_slice (Array.make 2#usize [ root, x ]))
      let (b2, c2) ← gates.xor GatesInst c1 s
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ b2, x ] : Array
          (gates.Bit Clause0_Wire) 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (ret, c2)
    else
      let i1 := Slice.len bits
      let half ← i1 / 2#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice (gates.Bit
          Clause0_Wire)) bits { «end» := half }
      let (low, c1) ← gates.onehot GatesInst c s gates.Bit.One
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice (gates.Bit
          Clause0_Wire)) bits { start := half }
      let (high, c2) ← gates.onehot GatesInst c1 s1 root
      gates.cross GatesInst c2 { low, high, root }
partial_fixpoint

end yedoma
